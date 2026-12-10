#!/usr/bin/env python3
"""M4a Stage B step 6: does Mathlib already have the general statement? For the top N kept
general theorems (data/m4a/selected.json):

* by name: strip the varying parts (the short names of the hole values, e.g. `Ioo`, `Ico`) from
  the members' names and look for a Mathlib declaration with what remains (`Ioo_union_left` →
  `union_left`), in any namespace;
* with `exact?`: state the general theorem as an `example` in the scope of its host file (which is
  imported, so the members themselves are visible but cannot match the general statement) and run
  `exact?` with a heartbeat budget.

Writes data/m4a/mathlib.json.
"""
import argparse, json, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
MATHLIB = os.path.join(ROOT, ".lake", "packages", "mathlib", "Mathlib")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:protected\s+|private\s+)?(?:theorem|lemma)\s+([^\s({\[:]+)", re.M)


def mathlib_names():
    names = {}
    for dp, _, fs in os.walk(MATHLIB):
        for f in fs:
            if f.endswith(".lean"):
                p = os.path.join(dp, f)
                for m in DECL.finditer(open(p, encoding="utf-8").read()):
                    names.setdefault(m.group(1).split(".")[-1], []).append(
                        os.path.relpath(p, MATHLIB))
    return names


def scope_lines(scope):
    ns = scope["namespace"]
    out = []
    for o in scope["open"]:
        if o[0] == "simple" and not o[2]:
            out.append(f"open {o[1]}")
        elif o[0] == "explicit":
            ns_ = o[2].rsplit(".", 1)[0]
            out.append(f"open {ns_} ({o[1]})")
    head = [f"namespace {ns}"] if ns not in ("[anonymous]", "") else []
    tail = [f"end {ns}"] if head else []
    return head, out, tail


def example_text(decl):
    first, rest = decl.split("\n", 1)
    first = re.sub(r"^theorem _root_\.\S+", "example", first)
    stmt = (first + "\n" + rest).split(" :=\n  ", 1)[0]
    return stmt + " := by\n  exact?"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", default=os.path.join(ROOT, "data", "m4a"))
    ap.add_argument("--top", type=int, default=10)
    ap.add_argument("--selected", default="selected.json",
                    help="selected.json (kept) or selected-all.json (proved, keep rule ignored)")
    ap.add_argument("--jobs", type=int, default=int(os.environ.get("M4A_JOBS", "3")))
    args = ap.parse_args()
    sel = json.load(open(os.path.join(args.data, args.selected)))
    fams = sel["families"][:args.top]
    recs = {}
    for f in fams:
        p = os.path.join(args.data, f"{f['host']}.tactics.jsonl")
        for line in open(p):
            x = json.loads(line)
            recs[x["name"]] = x
    names = mathlib_names()
    work = os.path.join(ROOT, ".lake", "m4a-mathlib")
    os.makedirs(work, exist_ok=True)
    tasks = []
    for f in fams:
        # by name
        # short names of the hole values' head constants: `Set.Ioo` → `Ioo`
        shorts = {v.strip("()@ ").split(" ")[0].split(".")[-1] for hs in f["holes"] for v in hs}
        cands = set()
        for u in f["uses"]:
            last = u[0].split(".")[-1]
            parts = [p for p in last.split("_") if p and p not in shorts]
            stripped = "_".join(parts)
            if "_" in stripped and stripped != last and stripped in names:
                cands.add(stripped)
        f["nameMatches"] = sorted(cands)
        # exact?
        host_member = next(u[0] for u in f["uses"] if u[1] == f["host"]) if any(
            u[1] == f["host"] for u in f["uses"]) else f["uses"][0][0]
        scope = recs.get(host_member, {}).get("scope", {"namespace": "[anonymous]", "open": []})
        head, opens, tail = scope_lines(scope)
        text = "\n".join([f"import {f['host']}", ""] + head + opens +
                         ["set_option maxHeartbeats 400000 in", example_text(f["decl"])] + tail) + "\n"
        p = os.path.join(work, f"g{f['id']:04d}.lean")
        open(p, "w").write(text)
        tasks.append((f, p))

    def run(t):
        f, p = t
        try:
            r = subprocess.run(["lake", "env", "lean", p], cwd=ROOT, capture_output=True, text=True,
                               timeout=600)
            out = r.stdout + r.stderr
        except subprocess.TimeoutExpired:
            out = "timeout"
        m = re.search(r"Try this:\s*(?:\[apply\]\s*)?(exact [^\n]*)", out)
        return f, (m.group(1) if m else None), out[:1500]

    res = []
    with ThreadPoolExecutor(args.jobs) as ex:
        for f, found, out in ex.map(run, tasks):
            print(f"{f['genName']}: name matches {f['nameMatches']}; exact?: {found}", flush=True)
            res.append({"id": f["id"], "genName": f["genName"], "nameMatches": f["nameMatches"],
                        "exact": found, "output": out})
    out = "mathlib.json" if args.selected == "selected.json" else "mathlib-all.json"
    json.dump(res, open(os.path.join(args.data, out), "w"), indent=1, ensure_ascii=False)


if __name__ == "__main__":
    main()
