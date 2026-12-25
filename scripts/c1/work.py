#!/usr/bin/env python3
"""C1 working loop and checks (SPEC §8, C1).

A sample file is edited in a working copy, .lake/c1/src/PATH.lean (PATH from the module name); the
corpus checkout itself is never touched. Subcommands:

  start MODULE           copy the pinned source to the working copy (if absent) and start the clock
  compile MODULE         elaborate the working copy with plain `lean` (fast feedback)
  measure MODULE         extract the original and the working copy with `paclib tactics` and check:
                         0 elaboration errors; every original theorem is still there with exactly
                         the same elaborated statement and no new `sorry`; outside the changed
                         proofs and the new lemma declarations, the text is unchanged; every changed
                         theorem belongs to a kept group and its proof mentions that group's lemma.
                         Prints the sizes (M1c metric).
  group MODULE ID STATUS [--lemma NAME] [--attempts N] [--verdict V] [--note TEXT]
                         record a group's outcome in data/c1/MODULE.json
  finish MODULE          stop the clock, write scripts/c1/edits/MODULE.patch (against the pinned
                         commit) and the sizes into data/c1/MODULE.json
  check PATCH...         (CI) apply each patch to the pinned source and run the checks of `measure`

Group statuses: kept | compiles, does not pay | failed: REASON | not attempted
"""
import argparse, json, os, re, shutil, subprocess, sys, time

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "m1c"))
import compress as m1c   # noqa: E402  (the M1c size metric)
import imports as impgraph  # noqa: E402

ROOT = ".lake/c1"
FILES = "scripts/c1/files.txt"
EDITS = "scripts/c1/edits"
DATA = "data/c1"
WS = re.compile(r"\s+")


HELDOUT = "scripts/au/heldout/files.txt"  # A1's held-out sample, same format
A4FILES = "scripts/au/a4/files.txt"  # A4's cross-file run, same format


def corpus_of(mod):
    for fn in (FILES, HELDOUT, A4FILES):
        if not os.path.exists(fn):
            continue
        for line in open(fn):
            if line.strip() and not line.startswith("#"):
                c, m = line.split()[:2]
                if m == mod:
                    return c
    sys.exit(f"{mod} is not in {FILES}, {HELDOUT} or {A4FILES}")


def lean_args(mod):
    p = f"scripts/m1d/{corpus_of(mod)}.opts"
    return open(p).read().split() if os.path.exists(p) else []


def rel(mod):
    return mod.replace(".", "/") + ".lean"


def orig_path(mod):
    p = impgraph.source(mod)
    if p is None:
        sys.exit(f"no source for {mod} (run scripts/m1d/fetch.sh)")
    return p


def work_path(mod, root=None):
    return os.path.join(root or f"{ROOT}/src", rel(mod))


def record_path(mod):
    return os.path.join(DATA, f"{mod}.json")


def load_record(mod):
    return json.load(open(record_path(mod)))


def save_record(mod, r):
    json.dump(r, open(record_path(mod), "w"), indent=1, ensure_ascii=False)


def extract(mod, src_root, out):
    """Run the M1c/M1d extractor on MODULE, reading its source from SRC_ROOT if given."""
    os.makedirs(out, exist_ok=True)
    env = dict(os.environ)
    if src_root:
        env["PACLIB_SOURCE_ROOT"] = src_root
    else:
        env.pop("PACLIB_SOURCE_ROOT", None)
    log = os.path.join(out, f"{mod}.log")
    with open(log, "w") as fh:
        rc = subprocess.run(["lake", "env", ".lake/build/bin/paclib", "tactics", "--out", out]
                            + lean_args(mod) + [mod], stdout=fh, stderr=subprocess.STDOUT,
                            env=env).returncode
    text = open(log).read()
    m = re.search(r"(\d+) elaboration errors", text)
    errors = int(m.group(1)) if m else None
    recs = [json.loads(l) for l in open(os.path.join(out, f"{mod}.tactics.jsonl"), encoding="utf-8")] \
        if rc == 0 else []
    return rc, errors, recs, text


def sz(b):
    return m1c.size(b.decode("utf-8"))


def analyse(mod, osrc, psrc, O, P, groups):
    """The checks of `measure`/`check`. Returns (problems, sizes)."""
    problems = []
    on = {r["name"]: r for r in O}
    pn = {r["name"]: r for r in P}
    for n, r in on.items():
        q = pn.get(n)
        if q is None:
            problems.append(f"theorem {n} is missing")
        elif q["type"] != r["type"] or not r["type"]:
            problems.append(f"theorem {n}: statement changed")
        elif q.get("sorry") and not r.get("sorry"):
            problems.append(f"theorem {n}: now depends on sorry")
    new = [q for n, q in pn.items() if n not in on]
    for q in new:
        if q.get("sorry"):
            problems.append(f"new lemma {q['name']} depends on sorry")
    changed = [n for n in on if n in pn and
               osrc[on[n]["start"]:on[n]["stop"]] != psrc[pn[n]["start"]:pn[n]["stop"]]]
    # outside changed proofs and new lemma commands, the text is the same (whitespace aside)
    def rest(src, cuts):
        out, last = [], 0
        for s, e, rep in sorted(cuts):
            out.append(src[last:s]); out.append(rep); last = e
        out.append(src[last:])
        return WS.sub(" ", b"".join(out).decode("utf-8")).strip()
    ocut = [(on[n]["start"], on[n]["stop"], b"\x00") for n in changed]
    pcut = [(pn[n]["start"], pn[n]["stop"], b"\x00") for n in changed] + \
           [(q["cmdStart"], q["stop"], b"") for q in new]
    if rest(osrc, ocut) != rest(psrc, pcut):
        problems.append("text outside the changed proofs and the new lemmas differs")
    # every changed theorem is a member of a kept group and uses its lemma
    kept = [g for g in groups if g.get("status") == "kept"]
    for n in changed:
        gs = [g for g in kept if n in g.get("members", []) + g.get("theorems", [])]
        if not gs:
            problems.append(f"theorem {n} changed but is in no kept group")
            continue
        body = psrc[pn[n]["start"]:pn[n]["stop"]].decode("utf-8")
        if not any(g.get("lemma") and g["lemma"].split(".")[-1] in body for g in gs):
            problems.append(f"theorem {n}: new proof does not use its group's lemma")
    for g in kept:
        if not g.get("lemma") or not any(q["name"].split(".")[-1] == g["lemma"].split(".")[-1]
                                         for q in new):
            problems.append(f"group {g.get('id')}: lemma {g.get('lemma')} not found among new declarations")
    proved = [n for n, r in on.items() if not r.get("sorry")]
    before = sum(sz(osrc[on[n]["start"]:on[n]["stop"]]) for n in proved)
    after_proofs = sum(sz(psrc[pn[n]["start"]:pn[n]["stop"]]) for n in proved if n in pn)
    lemmas = {q["name"]: sz(psrc[q["cmdStart"]:q["stop"]]) for q in new}
    after = after_proofs + sum(lemmas.values())
    per_thm = {n: [sz(osrc[on[n]["start"]:on[n]["stop"]]), sz(psrc[pn[n]["start"]:pn[n]["stop"]])]
               for n in changed}
    return problems, {"before": before, "afterProofs": after_proofs, "lemmaChars": lemmas,
                      "after": after, "shrink": round((before - after) / before, 4) if before else 0,
                      "changed": per_thm,
                      "newLemmas": {q["name"]: psrc[q["cmdStart"]:q["stop"]].decode("utf-8")
                                    for q in new}}


def original(mod):
    out = f"{ROOT}/out/orig"
    p = os.path.join(out, f"{mod}.tactics.jsonl")
    if os.path.exists(p) and os.path.getmtime(p) > os.path.getmtime(orig_path(mod)):
        return [json.loads(l) for l in open(p, encoding="utf-8")]
    rc, err, recs, text = extract(mod, None, out)
    if rc != 0 or err != 0:
        sys.exit(f"original {mod} does not extract cleanly:\n{text[-2000:]}")
    return recs


def measure(mod, src_root, groups, quiet=False):
    O = original(mod)
    rc, err, P, text = extract(mod, src_root, f"{ROOT}/out/{os.path.basename(src_root)}")
    if rc != 0 or err != 0:
        return [f"working copy does not elaborate cleanly ({err} errors):\n{text[-3000:]}"], None
    osrc = open(orig_path(mod), "rb").read()
    psrc = open(work_path(mod, src_root), "rb").read()
    return analyse(mod, osrc, psrc, O, P, groups)


def _orig_rec(mod, name):
    O = original(mod)
    r = [x for x in O if x["name"] == name or x["name"].endswith("." + name)]
    if len(r) != 1:
        sys.exit(f"{name}: {len(r)} matches")
    return r[0], open(orig_path(mod), "rb").read()


def reprove(mod, name, new):
    """Replace theorem NAME's original proof text (after `:=`) in the working copy by NEW."""
    r, osrc = _orig_rec(mod, name)
    old = osrc[r["start"]:r["stop"]]
    head = osrc[r["cmdStart"]:r["start"]]
    w = work_path(mod)
    src = open(w, "rb").read()
    i = src.find(head)
    if i < 0 or src.find(head, i + 1) >= 0:
        sys.exit(f"{name}: header not found exactly once")
    j = i + len(head)
    if src[j:j + len(old)] != old:
        sys.exit(f"{name}: proof already changed")
    open(w, "wb").write(src[:j] + new.encode() + src[j + len(old):])


def insert_before(mod, name, text):
    """Insert TEXT (a new declaration) before theorem NAME's command in the working copy."""
    r, osrc = _orig_rec(mod, name)
    head = osrc[r["cmdStart"]:r["start"]]
    w = work_path(mod)
    src = open(w, "rb").read()
    i = src.find(head)
    if i < 0 or src.find(head, i + 1) >= 0:
        sys.exit(f"{name}: header not found exactly once")
    open(w, "wb").write(src[:i] + text.rstrip().encode() + b"\n\n" + src[i:])


def show(mod, names):
    for n in names:
        r, osrc = _orig_rec(mod, n)
        print(osrc[r["cmdStart"]:r["stop"]].decode())
        print()


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    for c in ["start", "compile", "measure", "finish"]:
        sub.add_parser(c).add_argument("module")
    g = sub.add_parser("group")
    g.add_argument("module"); g.add_argument("id", type=int); g.add_argument("status")
    g.add_argument("--lemma"); g.add_argument("--attempts", type=int)
    g.add_argument("--verdict"); g.add_argument("--note")
    ck = sub.add_parser("check"); ck.add_argument("patches", nargs="+")
    a = ap.parse_args()

    if a.cmd == "start":
        w = work_path(a.module)
        os.makedirs(os.path.dirname(w), exist_ok=True)
        if not os.path.exists(w):
            shutil.copy(orig_path(a.module), w)
        r = load_record(a.module)
        r.setdefault("startedAt", time.strftime("%Y-%m-%dT%H:%M:%S"))
        save_record(a.module, r)
        print(w)
        for gr in r["groups"]:
            what = gr.get("lgg") if gr["kind"] == "family" else gr["text"]
            print(f"#{gr['id']} {gr['kind']} {gr['chars']} chars, "
                  f"{gr.get('members') or gr.get('theorems')}: {what[:300]}")
    elif a.cmd == "compile":
        p = subprocess.run(["lake", "env", "lean"] + lean_args(a.module) + [work_path(a.module)],
                           capture_output=True, text=True)
        out = (p.stdout + p.stderr).strip()
        errs = [l for l in out.splitlines() if ": error" in l]
        if errs:
            # print each error with the lines that follow it, up to the next message
            lines, show = out.splitlines(), []
            for i, l in enumerate(lines):
                if ": error" in l:
                    k = i + 1
                    while k < len(lines) and not re.match(r"^\S+\.lean:\d+:\d+: ", lines[k]) and k < i + 25:
                        k += 1
                    show += lines[i:k]
            print("\n".join(show)[:8000])
        else:
            print("ok")
        sys.exit(1 if errs or p.returncode else 0)
    elif a.cmd == "measure":
        r = load_record(a.module)
        probs, s = measure(a.module, f"{ROOT}/src", r["groups"])
        for p in probs:
            print("PROBLEM:", p)
        if s:
            print(json.dumps({k: v for k, v in s.items() if k != "newLemmas"}, indent=1))
        sys.exit(1 if probs else 0)
    elif a.cmd == "group":
        r = load_record(a.module)
        gr = next(x for x in r["groups"] if x["id"] == a.id)
        gr["status"] = a.status
        for k in ["lemma", "attempts", "verdict", "note"]:
            if getattr(a, k) is not None:
                gr[k] = getattr(a, k)
        save_record(a.module, r)
    elif a.cmd == "finish":
        r = load_record(a.module)
        probs, s = measure(a.module, f"{ROOT}/src", r["groups"])
        if probs:
            sys.exit("\n".join(probs))
        r["finishedAt"] = time.strftime("%Y-%m-%dT%H:%M:%S")
        r["minutes"] = round((time.mktime(time.strptime(r["finishedAt"], "%Y-%m-%dT%H:%M:%S")) -
                              time.mktime(time.strptime(r["startedAt"], "%Y-%m-%dT%H:%M:%S"))) / 60)
        r["result"] = s
        save_record(a.module, r)
        os.makedirs(EDITS, exist_ok=True)
        relp = rel(a.module)
        d = subprocess.run(["diff", "-u", "--label", f"a/{relp}", "--label", f"b/{relp}",
                            orig_path(a.module), work_path(a.module)], capture_output=True)
        open(os.path.join(EDITS, f"{a.module}.patch"), "wb").write(d.stdout)
        print(json.dumps({k: v for k, v in s.items() if k not in ("newLemmas", "changed")}))
    elif a.cmd == "check":
        bad = 0
        for p in a.patches:
            mod = os.path.basename(p)[:-len(".patch")]
            root = f"{ROOT}/check"
            w = work_path(mod, root)
            os.makedirs(os.path.dirname(w), exist_ok=True)
            shutil.copy(orig_path(mod), w)
            subprocess.run(["patch", "-s", "-p1", "-d", root, "-i", os.path.abspath(p)], check=True)
            probs, s = measure(mod, root, load_record(mod)["groups"])
            print(f"{mod}: " + ("ok, " + f"{s['before']} -> {s['after']} ({100 * s['shrink']:.1f}%)"
                                if not probs else "FAILED"), flush=True)
            for q in probs:
                print("  PROBLEM:", q)
            bad += bool(probs)
        sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
