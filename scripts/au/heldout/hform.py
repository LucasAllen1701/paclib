#!/usr/bin/env python3
"""A1 held-out set, step 2: put one held-out file in H-form and check the gate (docs/A1.md §6).

As A1's inputs (scripts/au/piece3.sh): the original file is copied to the working copy
(.lake/e1/src), the H-formalizer runs two passes (scripts/e1/hform.py --all), and the result is
kept in .lake/heldout/in, away from A1's own inputs. The antiunifier is not run. The gate: the
file compiles (no elaboration errors), every original theorem keeps its elaborated statement, and
the H-form census before and after is recorded. Writes data/a1/heldout/hform/MODULE.json.

usage: hform.py MODULE [--fresh]
"""
import argparse, json, os, re, shutil, subprocess, sys

HERE = os.path.dirname(__file__)
sys.path[:0] = [os.path.join(HERE, "..", "..", "c1"), os.path.join(HERE, "..", "..", "e1")]
import work  # noqa: E402
import hoist  # noqa: E402

ROOT = hoist.ROOT
IN = ".lake/heldout/in"
OUT = "data/a1/heldout/hform"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mod")
    ap.add_argument("--fresh", action="store_true")
    a = ap.parse_args()
    mod, rel = a.mod, work.rel(a.mod)
    wp, inp = os.path.join(ROOT, rel), os.path.join(IN, rel)
    os.makedirs(os.path.dirname(wp), exist_ok=True)
    shutil.copy(work.orig_path(mod), wp)
    before = hoist.census(mod, ROOT)
    if a.fresh or not os.path.exists(inp):
        for _ in (1, 2):
            subprocess.run([sys.executable, "scripts/e1/hform.py", mod, "--all"], check=True)
        os.makedirs(os.path.dirname(inp), exist_ok=True)
        shutil.copy(wp, inp)
    shutil.copy(inp, wp)
    after = hoist.census(mod, ROOT)
    _, e0, O, _ = work.extract(mod, None, "/tmp/heldout-orig")
    _, e1, P, _ = work.extract(mod, ROOT, "/tmp/heldout-new")
    hyg = lambda t: re.sub(r"\._@\.[^\s:()]*?\._hyg\.\d+", "", t)
    on = {r["name"]: hyg(r["type"]) for r in O}
    pn = {r["name"]: hyg(r["type"]) for r in P}
    changed = sorted(x for x in on if pn.get(x) != on[x])
    hf = lambda c: {x["theorem"] for x in c["hformList"] if x["hform"]}
    res = dict(module=mod, elabErrorsOrig=e0, elabErrors=e1, statementsChanged=changed,
               theorems=len(on), tacticTheorems=after["tacticTheorems"],
               hformBefore=before["hform"], hformAfter=after["hform"],
               leftHForm=sorted(hf(before) - hf(after)))
    res["gate"] = e1 == 0 and not changed
    os.makedirs(OUT, exist_ok=True)
    json.dump(res, open(f"{OUT}/{mod}.json", "w"), indent=1, ensure_ascii=False)
    print(f"{mod}: gate {'ok' if res['gate'] else 'FAILED'}, errors {e1}, statements changed {len(changed)}, "
          f"H-form {before['hform']} -> {after['hform']} of {after['tacticTheorems']}", flush=True)


if __name__ == "__main__":
    main()
