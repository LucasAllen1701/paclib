#!/usr/bin/env python3
"""The files and the statements that docs/join.md §3 reads, fixed by a seed.

usage: join_sample.py files                      40 Mathlib modules with at least 25 theorems
       join_sample.py marks OUTCOME N FILE.jsonl…  N lines with this outcome, in the order drawn
"""
import glob, json, os, random, re, sys

SEED = 20261230
# read while the tool was written
DEVELOPMENT = {"Mathlib.Order.Interval.Set.Basic", "Mathlib.Analysis.SpecialFunctions.Pow.Real", "Mathlib.GroupTheory.Index",
               "Mathlib.Topology.Order.Basic", "Mathlib.Data.Nat.Choose.Basic", "Mathlib.MeasureTheory.Integral.Lebesgue.Basic"}
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", ".lake", "packages", "mathlib")


def files():
    out = []
    for p in sorted(glob.glob(os.path.join(ROOT, "Mathlib", "**", "*.lean"), recursive=True)):
        m = os.path.relpath(p, ROOT)[:-5].replace("/", ".")
        if m in DEVELOPMENT or m.split(".")[1] in ("Tactic", "Lean", "Util", "Testing", "Deprecated", "Std"):
            continue
        if len(re.findall(r"^\s*(?:@\[.*\]\s*)?(?:protected |private |nonrec )*(?:theorem|lemma) ", open(p, encoding="utf-8").read(), re.M)) >= 25:
            out.append(m)
    return sorted(random.Random(SEED).sample(out, 40))


if __name__ == "__main__":
    if sys.argv[1] == "files":
        print("\n".join(files()))
    else:
        rs = [json.loads(x) for f in sorted(sys.argv[4:]) for x in open(f)]
        rs = [r for r in rs if r["outcome"] == sys.argv[2]]
        random.Random(SEED).shuffle(rs)
        for i, r in enumerate(rs[:int(sys.argv[3])], 1):
            print(f"### {i}. {r['way']}, {len(r['members'])} statements\n{r['statement']}")
            for m in r["members"]:
                print(f"  * {m['label']}: {' '.join(m['statement'].split())}")
            print()
