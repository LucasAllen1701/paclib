#!/usr/bin/env python3
"""The files and the statements that docs/join.md §6 reads, fixed by a seed.

usage: join_sample.py files [2]                  40 Mathlib modules with at least 25 theorems; with `2`, 40 more
       join_sample.py outside                    40 files outside Mathlib with at least 8 `have`s
       join_sample.py marks OUTCOME N FILE.jsonl…  N lines with this outcome, in the order drawn
"""
import glob, json, os, random, re, sys

SEED = 20261230
# read while the tool was written
DEVELOPMENT = {"Mathlib.Order.Interval.Set.Basic", "Mathlib.Analysis.SpecialFunctions.Pow.Real", "Mathlib.GroupTheory.Index",
               "Mathlib.Topology.Order.Basic", "Mathlib.Data.Nat.Choose.Basic", "Mathlib.MeasureTheory.Integral.Lebesgue.Basic"}
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", ".lake", "packages", "mathlib")


def files(which=1):
    out = []
    for p in sorted(glob.glob(os.path.join(ROOT, "Mathlib", "**", "*.lean"), recursive=True)):
        m = os.path.relpath(p, ROOT)[:-5].replace("/", ".")
        if m in DEVELOPMENT or m.split(".")[1] in ("Tactic", "Lean", "Util", "Testing", "Deprecated", "Std"):
            continue
        if len(re.findall(r"^\s*(?:@\[.*\]\s*)?(?:protected |private |nonrec )*(?:theorem|lemma) ", open(p, encoding="utf-8").read(), re.M)) >= 25:
            out.append(m)
    first = sorted(random.Random(SEED).sample(out, 40))
    return first if which == 1 else sorted(random.Random(SEED + 1).sample([m for m in out if m not in first], 40))


def outside():
    """Mathlib's Archive and Counterexamples, and compfiles, without the files that an earlier experiment used."""
    base = os.path.join(ROOT, "..", "..", "..")
    used = {w for f in ("scripts/c1/files.txt", "scripts/au/heldout/files.txt", "scripts/au/a4/files.txt") if os.path.exists(os.path.join(base, f))
            for line in open(os.path.join(base, f)) for w in line.split()}
    out = []
    for root, top in ((ROOT, "Archive"), (ROOT, "Counterexamples"), (os.path.join(base, ".lake", "corpora", "compfiles"), "Compfiles")):
        for p in sorted(glob.glob(os.path.join(root, top, "**", "*.lean"), recursive=True)):
            m = os.path.relpath(p, root)[:-5].replace(os.sep, ".")
            text = open(p, encoding="utf-8").read()
            if m not in used and len(re.findall(r"\bhave\b", text)) >= 8 and not re.search(r"\bsorry\b", text):
                out.append(m)
    return sorted(random.Random(SEED + 1).sample(out, 40))


if __name__ == "__main__":
    if sys.argv[1] == "files":
        print("\n".join(files(int(sys.argv[2]) if len(sys.argv) > 2 else 1)))
    elif sys.argv[1] == "outside":
        print("\n".join(outside()))
    else:
        rs = [json.loads(x) for f in sorted(sys.argv[4:]) for x in open(f)]
        rs = [r for r in rs if r["outcome"] == sys.argv[2]]
        random.Random(SEED).shuffle(rs)
        for i, r in enumerate(rs[:int(sys.argv[3])], 1):
            print(f"### {i}. {r['way']}, {len(r['members'])} statements\n{r['statement']}")
            for m in r["members"]:
                print(f"  * {m['label']}: {' '.join(m['statement'].split())}")
            print()
