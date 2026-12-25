#!/usr/bin/env python3
"""A1 piece 4: lemmas across files (SPEC §8, A1).

Runs the antiunifier over several files at once (`paclib au-cross`, Paclib/Tactic/AU/Cross.lean) on the
files as piece 3 left them (the working copies .lake/e1/src/PATH.lean; their state before this
script is saved to .lake/a1/cross-in/PATH.lean and every run starts from there), and puts the
lemmas it finds between files into shared modules:

* candidates with the same statement are one lemma with the instances of all of them, ranked as
  in a file (decision 4); only candidates with instances in at least two files are taken (a pair
  within one file is piece 3's);
* each lemma is a module of its own, `A1Shared.NAME` (.lake/a1/shared/A1Shared/NAME.lean,
  compiled there; a copy is kept in scripts/au/shared/), importing the modules its statement's
  constants come from and the instance files' own imports, less any module that imports one of
  the instance files (so that no file imports itself);
* each instance file imports the modules of the lemmas it uses, and each instance is rewritten as
  in a file (scripts/au/lemmas.py), kept only if the file compiles with it; a lemma is kept only
  if at least two instances use it.

Finally, for each file, the statements are compared with the original file's (C1's check) and the
H-form census is taken again.

usage: cross.py [MODULE...] [--report FILE]
Writes data/a1/cross.json (the report), data/a1/cross/MODULE.json (the gate, per file), and
scripts/au/edits/MODULE.patch (from the H-formalizer's output, pieces 3 and 4 together).
"""
import argparse, difflib, json, os, re, shutil, subprocess, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, os.path.join(HERE, "..", "e1"))
import work  # noqa: E402
import hoist  # noqa: E402
import batch  # noqa: E402
import importlib.util  # noqa: E402


def _load(name):
    """This folder's module of that name (scripts/c1 and scripts/e1 have their own)."""
    spec = importlib.util.spec_from_file_location(f"au_{name}", os.path.join(HERE, f"{name}.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


L = _load("lemmas")

_lean_args = work.lean_args


def _lean_args_or_none(mod):
    """A module outside the C1 sample (a test file) has no options."""
    try:
        return _lean_args(mod)
    except SystemExit:
        return []


work.lean_args = _lean_args_or_none
bar = _load("bar")

ROOT = hoist.ROOT
START = ".lake/a1/cross-in"
SHARED = ".lake/a1/shared"
KEEP = "scripts/au/shared"
OUT = "data/a1/cross"


def shared_env():
    """LEAN_PATH with the shared modules, for every compile of an instance file."""
    os.makedirs(SHARED, exist_ok=True)
    p = os.path.abspath(SHARED)
    cur = os.environ.get("LEAN_PATH", "")
    if p not in cur.split(":"):
        os.environ["LEAN_PATH"] = p + (":" + cur if cur else "")


def run_cross(mods, out):
    """Each file in its own process, in order: it writes its portable units for the later files
    and pairs its own with the earlier files' (Paclib/Tactic/AU/Cross.lean). The reports are merged."""
    d = ".lake/a1/cross"
    os.makedirs(d, exist_ok=True)
    env = dict(os.environ, PACLIB_SOURCE_ROOT=ROOT)
    rep = dict(files={}, deps={}, candidates=[], portable=0, pairs=0, tried=0)
    exports = []
    for m in mods:
        exp, o = f"{d}/{m}.units.json", f"{d}/{m}.json"
        units = [x for e in exports for x in ("--units", e)]
        r = subprocess.run(["lake", "env", ".lake/build/bin/paclib", "au-cross", "--max", "30000",
                            "--pairs", os.environ.get("PACLIB_AU_PAIRS", "500"),
                            "--seconds", os.environ.get("PACLIB_AU_SECONDS", "300"), "--out", o,
                            "--export", exp, "--batch", ",".join(mods)] + units + work.lean_args(m) + [m],
                           env=env, capture_output=True, text=True)
        print("\n".join(l for l in r.stderr.splitlines() if l.startswith("[cross]")), flush=True)
        if r.returncode != 0:
            sys.exit(f"au-cross failed on {m}:\n{r.stdout[-2000:]}{r.stderr[-3000:]}")
        exports.append(exp)
        j = json.load(open(o))
        rep["files"][m] = {k: j[k] for k in ("decls", "imports", "units", "portable", "earlier", "pairs", "tried", "seconds")}
        rep["deps"].update(j["deps"])
        rep["candidates"] += j["candidates"]
        for k in ("portable", "pairs", "tried"):
            rep[k] += j[k]
    json.dump(rep, open(out, "w"), indent=1, ensure_ascii=False)
    return rep


def group(rep):
    out = {}
    for c in rep["candidates"]:
        if not (c.get("proof") and c.get("source") and not c["shallow"] and c["nontrivial"]):
            continue
        g = out.setdefault(c["source"], dict(source=c["source"], name=c["name"], proof=c["proof"],
                                             premises=c["premises"], route=c["route"], body=c.get("body", ""),
                                             opens=c.get("opens", []), needs=[], insts=[], keys=set()))
        for n in c.get("needs", []):
            if n not in g["needs"]:
                g["needs"].append(n)
        for u, app in zip((c["u1"], c["u2"]), c["apps"]):
            k = (u["module"], u["decl"], u["kind"], u["step"], u["stepOcc"], tuple(u["line"] or ()), u["width"],
                 u["ofStep"], u["type"])
            if k not in g["keys"]:
                g["keys"].add(k)
                g["insts"].append(dict(u=u, app=app))
    gs = [g for g in out.values() if len({i["u"]["module"] for i in g["insts"]}) >= 2]
    gs.sort(key=lambda g: (-len(g["insts"]), g["premises"], len(g["source"])))
    return gs


def import_end(f):
    """Byte offset just after the file's last `import` line."""
    last = None
    for i, l in enumerate(f.lines):
        if l.startswith("import "):
            last = i
        elif l.strip() and not l.startswith("--") and last is not None:
            break
    return f.off(last + 1) if last is not None else 0


def shared_module(rep, g, name, mods):
    """The text of the lemma's shared module, or None when one of its imports imports an
    instance file."""
    deps = rep["deps"]
    imps = []
    for n in g["needs"] + [i for m in mods for i in rep["files"][m]["imports"]]:
        if n in imps or n.startswith("Init.") or n == "Init":
            continue
        if set(deps.get(n, [])) & set(mods):
            if n in g["needs"]:
                return None
            continue
        imps.append(n)
    head = "".join(f"import {n}\n" for n in imps)
    opens = "".join(f"{o}\n" for o in g["opens"])
    users = ", ".join(sorted({f"{i['u']['module']}.{i['u']['decl'].split('.')[-1]}" for i in g["insts"]}))
    doc = f"/-- Found by the antiunifier (A1, across files): used by {users}. -/\n"
    if g.get("body"):
        thm = f"theorem {name} : {g['source']} := by{g['body']}\n"
    else:
        call = g["proof"].split("; ", 1)[1] if g["proof"].startswith("intros; ") else g["proof"]
        thm = f"theorem {name} : {g['source']} := by\n  intros\n  {call}\n"
    return f"{head}\n{opens}\n{doc}{thm}"


def compile_shared(name, text, mod):
    path = os.path.join(SHARED, "A1Shared", f"{name}.lean")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    open(path, "w").write(text)
    r = subprocess.run(["lake", "env", "lean"] + work.lean_args(mod) +
                       ["-o", path[:-5] + ".olean", "-i", path[:-5] + ".ilean", path],
                       capture_output=True, text=True)
    errs = [l for l in (r.stdout + r.stderr).splitlines() if ": error" in l]
    return r.returncode == 0 and not errs, (r.stdout + r.stderr)[-600:]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mods", nargs="*")
    ap.add_argument("--all", action="store_true", help="batch 3 too (piece 5)")
    ap.add_argument("--report")
    a = ap.parse_args()
    mods = a.mods or bar.BATCH1 + bar.BATCH2 + (bar.BATCH3 if a.all else [])
    shared_env()
    # every run starts from the files as piece 3 left them
    src_in = {}
    for m in mods:
        rel = work.rel(m)
        wp, sp = os.path.join(ROOT, rel), os.path.join(START, rel)
        if not os.path.exists(sp):
            os.makedirs(os.path.dirname(sp), exist_ok=True)
            shutil.copy(wp, sp)
        shutil.copy(sp, wp)
        src_in[m] = open(wp, "rb").read()
    if os.path.isdir(os.path.join(SHARED, "A1Shared")):
        shutil.rmtree(os.path.join(SHARED, "A1Shared"))
    rep = json.load(open(a.report)) if a.report else run_cross(mods, "data/a1/cross.json")
    files = {m: L.File(src_in[m]) for m in mods}
    reps = {m: dict(decls=rep["files"][m]["decls"]) for m in mods if m in rep["files"]}
    gs = group(rep)
    print(f"{len(rep['candidates'])} candidates, {len(gs)} lemmas with instances in two files", flush=True)
    # plans: a name, a shared module, and the instance edits of each file
    taken, used, plans = set(), {m: [] for m in mods}, []
    for g in gs:
        name, base, k = g["name"], g["name"], 2
        while name in taken or any(re.search(r"(?<![\w.'])" + re.escape(name) + r"(?![\w'])", files[m].src.decode())
                                   for m in files):
            name = f"{base}_{k}"
            k += 1
        insts = []
        for it in g["insts"]:
            m = it["u"]["module"]
            app = it["app"]
            app = name + app[len(app.split(" ", 1)[0]):]
            es, why = L.instance_edits(reps[m], files[m], it["u"], app, name)
            if not es:
                insts.append(dict(it, why=why, cands=[]))
                continue
            span = (min(e[0] for e in es), max(e[1] for e in es))
            if any(x < span[1] and span[0] < y for x, y in used[m]):
                insts.append(dict(it, why="overlaps a better lemma's instance", cands=[]))
                continue
            insts.append(dict(it, why="", cands=es, span=span))
        live = [i for i in insts if i["cands"]]
        lm = sorted({i["u"]["module"] for i in live})
        p = dict(g=g, name=name, insts=insts, skip=True, mods=lm)
        plans.append(p)
        if len(live) < 2 or len(lm) < 2:
            p["result"] = "skipped: fewer than two files' instances can be rewritten"
            continue
        text = shared_module(rep, g, name, lm)
        if text is None:
            p["result"] = "skipped: its statement needs a module that imports an instance file"
            continue
        ok, log = compile_shared(name, text, lm[0])
        if not ok:
            p["result"] = "shared module does not compile: " + log
            print(f"{name}: shared module does not compile", flush=True)
            continue
        taken.add(name)
        for i in live:
            used[i["u"]["module"]].append(i["span"])
        p.update(skip=False, text=text, choice={id(i): 0 for i in live})

    def edits_for(m):
        f = files[m]
        es = []
        for pi, p in enumerate(plans):
            if p["skip"] or m not in p["mods"]:
                continue
            mine = [(ii, it) for ii, it in enumerate(p["insts"]) if it["u"]["module"] == m and it["cands"]
                    and p["choice"].get(id(it)) is not None]
            if not mine:
                continue
            at = import_end(f)
            es.append(dict(start=at, end=at, text=f"import A1Shared.{p['name']}\n".encode(), tag=(pi, -1, m)))
            for ii, it in mine:
                x, y, t = it["cands"][p["choice"][id(it)]]
                es.append(dict(start=x, end=y, text=t, tag=(pi, ii, m), rec=it))
        return es

    def apply_mod(m):
        wp = os.path.join(ROOT, work.rel(m))
        open(wp, "wb").write(src_in[m])
        es = edits_for(m)
        kept = batch.apply_batch(m, wp, es) if es else []
        return {e["tag"] for e in kept}, es

    tags = {}
    for rnd in range(3):
        again = False
        for m in mods:
            tags[m], es = apply_mod(m)
            for e in es:
                if e["tag"] not in tags[m] and e.get("error") and isinstance(e.get("rec"), dict):
                    e["rec"].setdefault("errors", []).append(e["error"][:200])
        for pi, p in enumerate(plans):
            if p["skip"]:
                continue
            for ii, it in enumerate(p["insts"]):
                c = p["choice"].get(id(it))
                m = it["u"]["module"]
                if c is None or (pi, ii, m) in tags[m]:
                    continue
                if c + 1 < len(it["cands"]):
                    p["choice"][id(it)] = c + 1
                    again = True
                else:
                    p["choice"][id(it)] = None
        if not again:
            break
    # a lemma is kept if at least two instances use it
    drop = set()
    for pi, p in enumerate(plans):
        if p["skip"]:
            continue
        uses = [(ii, it) for ii, it in enumerate(p["insts"]) if (pi, ii, it["u"]["module"]) in tags[it["u"]["module"]]]
        if len(uses) < 2:
            p["skip"] = True
            p["result"] = f"reverted: used {len(uses)} time(s)"
            drop |= set(p["mods"])
        else:
            for ii, it in enumerate(p["insts"]):
                if (pi, ii, it["u"]["module"]) not in tags[it["u"]["module"]]:
                    p["choice"][id(it)] = None
            p["result"] = f"kept, used {len(uses)} times"
            p["uses"] = [(it["u"]["module"], it["u"]["decl"].split(".")[-1], it["u"]["kind"], it["u"]["step"])
                         for _, it in uses]
    for m in mods:
        if m in drop or any(not p["skip"] for p in plans):
            tags[m], _ = apply_mod(m)
    # the gate, per file
    os.makedirs(OUT, exist_ok=True)
    os.makedirs(os.path.join(KEEP, "A1Shared"), exist_ok=True)
    for f in os.listdir(os.path.join(KEEP, "A1Shared")):
        os.remove(os.path.join(KEEP, "A1Shared", f))
    log = []
    for p in plans:
        log.append(dict(lemma=p["name"], statement=p["g"]["source"], proof=p["g"]["proof"], route=p["g"]["route"],
                        premises=p["g"]["premises"], instances=len(p["insts"]), modules=p["mods"],
                        result=p.get("result", ""), uses=p.get("uses", []),
                        notes=[dict(module=it["u"]["module"], decl=it["u"]["decl"], kind=it["u"]["kind"],
                                    step=it["u"]["step"], app=it["app"], why=it.get("why"), errors=it.get("errors"))
                               for it in p["insts"]]))
        print(f"{p['name']}: {p.get('result', '')}  [{p['g']['source'][:100]}]", flush=True)
        if not p["skip"]:
            shutil.copy(os.path.join(SHARED, "A1Shared", f"{p['name']}.lean"), os.path.join(KEEP, "A1Shared"))
    json.dump(dict(portable=rep.get("portable"), pairs=rep.get("pairs"), tried=rep.get("tried"),
                   files={m: {k: v for k, v in x.items() if k != "decls"} for m, x in rep["files"].items()},
                   candidates=len(rep["candidates"]), lemmas=log),
              open("data/a1/cross-lemmas.json", "w"), indent=1, ensure_ascii=False)
    for m in mods:
        rel = work.rel(m)
        final = open(os.path.join(ROOT, rel), encoding="utf-8").read()
        if final.encode() == src_in[m]:
            continue
        inp = os.path.join(L.IN, rel)
        if not os.path.exists(inp):
            print(f"{m}: no H-formalizer input (not a corpus file), gate not checked")
            continue
        rc0, e0, O, _ = work.extract(m, None, "/tmp/a1-cross-orig")
        rc1, e1, P, _ = work.extract(m, ROOT, "/tmp/a1-cross-new")
        hyg = lambda t: re.sub(r"\._@\.[^\s:()]*?\._hyg\.\d+", "", t)
        on = {r["name"]: hyg(r["type"]) for r in O}
        pn = {r["name"]: hyg(r["type"]) for r in P}
        changed = [x for x in on if pn.get(x) != on[x]]
        after = hoist.census(m, ROOT)
        before_p = f"data/a1/lemmas/{m}.json"
        d = json.load(open(before_p)) if os.path.exists(before_p) else {}
        # H-form against the H-formalizer's output (the census piece 3 took first)
        hf = lambda c: {x["theorem"] for x in c["hformList"] if x["hform"]}
        shutil.copy(os.path.join(ROOT, rel), "/tmp/a1-cross-final.lean")
        shutil.copy(inp, os.path.join(ROOT, rel))
        before = hoist.census(m, ROOT)
        shutil.copy("/tmp/a1-cross-final.lean", os.path.join(ROOT, rel))
        left = sorted(hf(before) - hf(after))
        res = dict(module=m, elabErrors=e1, statementsChanged=changed, hformBefore=d.get("hformBefore", before["hform"]),
                   hformAfter=after["hform"], leftHForm=left, tacticTheorems=after["tacticTheorems"],
                   uses=[(x["lemma"], u) for x in log for u in x["uses"] if u[0] == m])
        json.dump(res, open(f"{OUT}/{m}.json", "w"), indent=1, ensure_ascii=False)
        open(f"scripts/au/edits/{m}.patch", "w").writelines(difflib.unified_diff(
            open(inp, encoding="utf-8").read().splitlines(keepends=True), final.splitlines(keepends=True),
            fromfile=f"a/{rel}", tofile=f"b/{rel}"))
        print(json.dumps({k: v for k, v in res.items() if k != "uses"}, ensure_ascii=False))


if __name__ == "__main__":
    main()
