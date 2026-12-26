#!/usr/bin/env python3
"""M4a Stage B, steps 3-5: select, place, rewrite, compile, revert.

Reads the generalizer results (data/m4a/gen/out*.jsonl) and:

1. places each general theorem in a corpus file, just before its first member there (SPEC §5.7.1:
   statements and names stay; the user's placement decision: in-file, so the general theorem may
   use lemmas of that file). A family whose members are in several files is placed in the member
   file that every other member file imports; if there is none it is skipped ("cross-file, no
   common host");
2. rewrites every member that the generalizer could close with a one-line use;
3. keeps a general theorem only if at least 2 members use it and the characters saved (M1c metric:
   proof text after `:=`, comments removed, whitespace collapsed) exceed the size of its full
   declaration;
4. compiles every rewritten file (at most JOBS at a time), reverts the members whose proof has an
   error, drops general theorems that do not compile in place, re-selects and repeats until every
   file compiles;
5. writes scripts/m4a/edits.json (for scripts/m4a/check.py and CI), data/m4a/selected.json (for
   the report) and the listing deprecated/Learned/Statements.lean.
"""
import argparse, collections, glob, json, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "m1c"))
import compress as m1c  # noqa: E402
import imports as impgraph  # noqa: E402

ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
ERR = re.compile(r"^(.*?\.lean):(\d+):(\d+): error")


def line_of(src, pos):
    return src.count(b"\n", 0, pos) + 1


class Fam:
    def __init__(self, r, census_fam, thms, recs):
        self.id = r["id"]
        self.r = r
        self.census = census_fam
        self.decl = r["decl"]
        self.decl_size = m1c.size(r["decl"])
        self.key = (r["id"], r.get("sub", 0))
        by_name = {thms[j].name: thms[j] for j in census_fam["theoremIdx"]}
        self.members = []   # (Thm, new proof text) for members the generalizer closed
        self.all_members = []   # the (sub)family's members
        for m in r["members"]:
            t = by_name[m["name"]]
            self.all_members.append(t)
            if m["ok"]:
                self.members.append((t, m["proof"]))
        self.cmd_start = {t.name: recs[(t.module, t.start)]["cmdStart"] for t in self.all_members}
        self.host = None
        self.dropped = None   # reason
        # members tagged `@[to_additive]` / `@[to_dual]` translate their proofs, so the general
        # theorem they use must be translatable too: give it the same attributes
        attrs = set()
        for t, _ in self.members:
            x = recs[(t.module, t.start)]
            head = src_of(t.module)[x["cmdStart"]:x["declStart"]].decode("utf-8", "replace")
            for a in ("to_additive", "to_dual"):
                if re.search(r"\b" + a + r"\b", head):
                    attrs.add(a)
        name = r["genName"]
        tags = [f"{a} _root_.{name}_{'add' if a == 'to_additive' else 'dual'}" for a in sorted(attrs)]
        self.decl = (f"@[{', '.join(tags)}]\n" if tags else "") + r["decl"]
        self.decl_size = m1c.size(self.decl)

    def saving(self, live):
        return sum(t.src_size - m1c.size(p) for t, p in self.members if t.name in live) - self.decl_size

    def live_members(self, reverted):
        return [(t, p) for t, p in self.members if t.name not in reverted]


_SRC = {}


def src_of(mod):
    if mod not in _SRC:
        _SRC[mod] = open(impgraph.source(mod), "rb").read()
    return _SRC[mod]


def choose_host(f):
    mods = sorted({t.module for t in f.all_members})
    if len(mods) == 1:
        return mods[0]
    for m in mods:
        if all(m in impgraph.closure([o]) for o in mods):
            return m
    return None


def build_files(fams, reverted):
    """Per module: list of edits (start, stop, before, after, kind, family id, member name)."""
    edits = collections.defaultdict(list)
    for f in fams:
        live = f.live_members(reverted)
        # insertion point: the first member (any member, rewritten or not) in the host file
        pos = min(f.cmd_start[t.name] for t in f.all_members if t.module == f.host)
        edits[f.host].append((pos, pos, "", f.decl + "\n\n", "decl", f.key, None))
        for t, p in live:
            edits[t.module].append((t.start, t.stop, t.text, p, "member", f.key, t.name))
    return edits


def render(mod, es, src):
    out = bytearray()
    pos = 0
    spans = []   # (out_start_line, out_end_line, kind, fid, name)
    # insertions before replacements at the same offset
    for e in sorted(es, key=lambda e: (e[0], e[1] != e[0])):
        start, stop, before, after, kind, fid, name = e
        assert src[start:stop].decode("utf-8") == before
        out += src[pos:start]
        l0 = out.count(b"\n") + 1
        out += after.encode()
        l1 = out.count(b"\n") + 1
        spans.append((l0, l1, kind, fid, name))
        pos = stop
    out += src[pos:]
    return bytes(out), spans


def compile_all(files_src, work, jobs):
    paths = []
    for mod, data in files_src.items():
        p = os.path.join(work, mod.replace(".", "/") + ".lean")
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, "wb").write(data)
        paths.append((mod, p))

    def one(x):
        mod, p = x
        r = subprocess.run(["lake", "env", "lean", *m1c.LEAN_ARGS, p], cwd=ROOT,
                           capture_output=True, text=True)
        out = r.stdout + r.stderr
        lines = sorted({int(m.group(2)) for m in map(ERR.match, out.splitlines()) if m})
        return mod, r.returncode, lines, out
    res = {}
    with ThreadPoolExecutor(jobs) as ex:
        for mod, rc, lines, out in ex.map(one, paths):
            res[mod] = (rc, lines, out)
            print(f"  {'ok' if rc == 0 and not lines else 'FAILED':6} {mod}"
                  f"{'' if not lines else f' (errors at lines {lines[:8]})'}", flush=True)
    return res


def write_listing(data):
    """deprecated/Learned/Statements.lean: the kept general theorems, then the proved ones that the keep
    rule rejected (from selected.json and selected-all.json, whichever exist)."""
    def load(name):
        p = os.path.join(data, name)
        return json.load(open(p))["families"] if os.path.exists(p) else []
    kept = load("selected.json")
    kept_keys = {(d["id"], d["sub"]) for d in kept}
    unkept = [d for d in load("selected-all.json") if (d["id"], d["sub"]) not in kept_keys]
    out = ["/-",
           "Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.",
           "-/",
           "",
           "/-!",
           "# M4a: learned general theorems (listing)",
           "",
           "Generated by `scripts/m4a/apply.py`; do not edit. Each general theorem lives in the corpus",
           "file named above it, just before its first member, because its proof may use lemmas of",
           "that file (M4a placement decision, see docs/M4a.md). This file is a listing: the",
           "declarations are kept in comments and it is not built. `scripts/m4a/check.py` re-applies",
           "them in place and compiles them.",
           "-/", "",
           f"/-! ## Kept by the keep rule: {len(kept)} -/", ""]

    def entry(d):
        return [f"/- {d['genName']}: in {d['host']}; used by {len(d['uses'])} member(s) in "
                f"{len(d['files'])} file(s); saves {d['saving']} characters (declaration "
                f"{d['declSize']})"
                + (f"; same-file lemmas: {', '.join(d['sameFileDeps'][:6])}" if d["sameFileDeps"] else "")
                + "\n  uses: " + ", ".join(u[0] for u in d["uses"]),
                "", d["decl"].replace("-/", "- /"), "-/", ""]
    for d in kept:
        out += entry(d)
    out += [f"/-! ## Proved and compiled in place, but rejected by the keep rule: {len(unkept)}",
            "",
            "They save less than their declaration size (`scripts/m4a/edits-unkept.json`; checked by",
            "`scripts/m4a/check.py` too). -/", ""]
    for d in sorted(unkept, key=lambda d: -d["saving"]):
        out += entry(d)
    open(os.path.join(ROOT, "deprecated", "Learned", "Statements.lean"), "w").write("\n".join(out))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", default=os.path.join(ROOT, "data", "m4a"))
    ap.add_argument("--corpus", default=os.path.join(ROOT, "scripts", "m1c", "corpus.txt"))
    ap.add_argument("--jobs", type=int, default=int(os.environ.get("M4A_JOBS", "3")))
    ap.add_argument("--work", default=os.path.join(ROOT, ".lake", "m4a-apply"))
    ap.add_argument("--all", action="store_true",
                    help="ignore the keep rule: place and compile every proved general theorem "
                         "used by at least one member (writes edits-unkept.json and "
                         "selected-all.json; a validation of the pipeline, not the result)")
    ap.add_argument("--edits", default=None,
                    help="where to write the edits (default: scripts/m4a/edits.json, or "
                         "edits-unkept.json with --all)")
    ap.add_argument("--no-listing", action="store_true",
                    help="do not write the listing deprecated/Learned/Statements.lean (M1d)")
    args = ap.parse_args()
    if args.all:
        args.work += "-all"

    mods = open(args.corpus).read().split()
    files, thms = m1c.load(args.data, mods)
    src = {f.module: f.src for f in files}
    recs = {}
    for mod in mods:
        for line in open(os.path.join(args.data, f"{mod}.tactics.jsonl")):
            x = json.loads(line)
            recs[(mod, x["start"])] = x
    census = json.load(open(os.path.join(args.data, "census.json")))["families"]
    results = {}
    for p in glob.glob(os.path.join(args.data, "gen", "out*.jsonl")):
        for line in open(p):
            r = json.loads(line)
            results[(r["id"], r.get("sub", 0))] = r

    fams, skipped = [], collections.Counter()
    for (fid, sub), r in sorted(results.items()):
        if not r["ok"]:
            skipped["generalizer: " + r["stage"]] += 1
            continue
        f = Fam(r, census[fid], thms, recs)
        f.host = choose_host(f)
        if f.host is None:
            skipped["cross-file, no common host"] += 1
            continue
        fams.append(f)

    reverted = set()      # member names reverted after a compile error
    dropped = {}          # family id -> reason
    rounds = 0
    while True:
        rounds += 1
        live = [f for f in fams if f.key not in dropped]
        for f in live:
            names = {t.name for t, _ in f.live_members(reverted)}
            if len(names) < (1 if args.all else 2):
                dropped[f.key] = "fewer than 2 members use it" if not args.all else "no member uses it"
            elif not args.all and f.saving(names) <= 0:
                dropped[f.key] = "saves less than its declaration size"
        live = [f for f in fams if f.key not in dropped]
        edits = build_files(live, reverted)
        rendered = {m: render(m, es, src[m]) for m, es in edits.items()}
        print(f"round {rounds}: {len(live)} general theorems, "
              f"{sum(len(f.live_members(reverted)) for f in live)} rewritten members, "
              f"{len(rendered)} files", flush=True)
        if not rendered:
            break
        res = compile_all({m: d for m, (d, _) in rendered.items()}, args.work, args.jobs)
        changed = False
        for mod, (rc, lines, out) in res.items():
            if rc == 0 and not lines:
                continue
            spans = rendered[mod][1]
            for ln in lines:
                hit = [s for s in spans if s[0] <= ln <= s[1]]
                if not hit:
                    # an error outside the edits: blame the nearest edit above it
                    above = [s for s in spans if s[0] <= ln]
                    hit = [max(above, key=lambda s: s[0])] if above else spans[:1]
                for l0, l1, kind, fid, name in hit:
                    if kind == "decl":
                        if fid not in dropped:
                            dropped[fid] = "general theorem does not compile in place"
                            changed = True
                    elif name not in reverted:
                        reverted.add(name)
                        changed = True
            if rc != 0 and not lines:
                for s in spans:
                    if s[2] == "decl":
                        dropped.setdefault(s[3], "file failed without an error position")
                changed = True
        if not changed:
            break

    live = [f for f in fams if f.key not in dropped]
    # edits.json for CI
    edits_out = []
    for f in live:
        pos = min(f.cmd_start[t.name] for t in f.all_members if t.module == f.host)
        edits_out.append({"module": f.host, "start": pos, "stop": pos, "before": "",
                          "after": f.decl + "\n\n", "kind": "decl", "family": list(f.key),
                          "anchor": src[f.host][pos:pos + 160].decode("utf-8", "ignore")[:40]})
        for t, p in f.live_members(reverted):
            edits_out.append({"module": t.module, "start": t.start, "stop": t.stop,
                              "before": t.text, "after": p, "kind": "member", "family": list(f.key),
                              "theorem": t.name})
    edits_out.sort(key=lambda e: (e["module"], e["start"], e["kind"] != "decl"))
    edits_path = args.edits or os.path.join(HERE, "edits-unkept.json" if args.all else "edits.json")
    json.dump(edits_out, open(edits_path, "w"),
              indent=1, ensure_ascii=False)

    sel = {"rounds": rounds, "skipped": dict(skipped),
           "dropped": dict(collections.Counter(dropped.values())),
           "considered": len(fams), "families": []}
    for f in sorted(live, key=lambda f: -f.saving({t.name for t, _ in f.live_members(reverted)})):
        names = [t.name for t, _ in f.live_members(reverted)]
        sel["families"].append({
            "id": f.id, "sub": f.key[1], "genName": f.r["genName"], "host": f.host,
            "decl": f.decl, "declSize": f.decl_size, "saving": f.saving(set(names)),
            "uses": [[t.name, t.module, t.text, p, t.src_size, m1c.size(p)]
                     for t, p in f.live_members(reverted)],
            "files": sorted({t.module for t, _ in f.live_members(reverted)}),
            "familySize": len(f.all_members), "holes": f.r["holes"], "hyps": f.r["hyps"],
            "proofMethod": f.r["proofMethod"], "sameFileDeps": f.r["sameFileDeps"],
            "usedModules": f.r["usedModules"], "holeKinds": f.census["holeKinds"],
            "dual": f.census["dual"]})
    sel["reverted"] = sorted(reverted)
    json.dump(sel, open(os.path.join(args.data, "selected-all.json" if args.all else "selected.json"), "w"),
              indent=1, ensure_ascii=False)
    if not args.no_listing:
        write_listing(args.data)

    corpus_chars = sum(t.src_size for t in thms)
    saved = sum(d["saving"] for d in sel["families"])
    print(f"kept {len(sel['families'])} general theorems, "
          f"{sum(len(d['uses']) for d in sel['families'])} rewritten members; "
          f"net saving {saved} of {corpus_chars} = {100 * saved / corpus_chars:.2f}%")
    print("skipped:", dict(skipped), "dropped:", dict(sel["dropped"]))


if __name__ == "__main__":
    main()
