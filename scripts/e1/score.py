#!/usr/bin/env python3
"""E1: H-form score of one module (theorems without `sorry`, `e1_` helpers left out).

Prints `MODULE hform strict total`: `hform` is the owner's definition of 2026-12-20 (steps, then a
leaf proof of the goal), `strict` the earlier one-call-per-step definition. Writes the per-theorem
records to OUT (default /tmp/score-MODULE.json).

Usage: python3 scripts/e1/score.py ROOT MODULE [OUT]
"""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, "..", "c1")]
import hoist  # noqa: E402

root, mod = sys.argv[1], sys.argv[2]
out = sys.argv[3] if len(sys.argv) > 3 else f"/tmp/score-{mod}.json"
c = hoist.census(mod, root)
hl = [h for h in c["hformList"]
      if not h["theorem"].split(".")[-1].startswith("e1_") and not h.get("sorry")]
json.dump(hl, open(out, "w"), ensure_ascii=False, indent=1)
print(mod, sum(h["hform"] for h in hl), sum(h.get("strict", False) for h in hl), len(hl))
