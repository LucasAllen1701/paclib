"""Best cross-theorem generalisation per sibling set from `paclib proofau` output.

A generalisation qualifies when both siblings are its instances and every hypothesis
it adds is proved in each sibling by one call (rfl, decide, simp or grind).
Usage: python3 scripts/e1/proofau_best.py data/e1/proofau/*.json
"""
import json
import sys

for path in sys.argv[1:]:
    j = json.load(open(path))
    cross = [r for r in j["results"] if r["d1"] != r["d2"] and r["siblingsOk"]]
    checked = [r for r in cross if r["hypCalls"]]
    good = [r for r in checked if all(a != "-" and b != "-" for a, b in r["hypCalls"])]
    print(f"== {path}: {j['candidates']} subterms, {j['pairs']} pairs, {len(cross)} cross-theorem "
          f"generalisations, {len(checked)} checked, {len(good)} with one-call hypotheses")
    for title, rs in (("best with one-call hypotheses", good), ("largest overall", cross)):
        if not rs:
            continue
        r = max(rs, key=lambda r: (r["size1"], r["score"]))
        print(f"-- {title}: {r['d1']} ~ {r['d2']}, proof size {r['size1']}/{r['size2']}, "
              f"{r['holes']} holes ({r['propHoles']} hypotheses), statement re-elaborates: {r['roundTrip']}, "
              f"hypothesis calls: {r['hypCalls']}")
        print(r["statement"][:1500])
    print()
