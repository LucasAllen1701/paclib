#!/usr/bin/env python3
"""A1: print the candidates of a `paclib au` report (nontrivial first).

Usage: python3 scripts/au/show.py REPORT.json [--all]
"""
import json, sys

j = json.load(open(sys.argv[1]))
print("units", j["units"], "pairs", j["pairs"], "tried", j["tried"], "found", j["found"])
cs = j["candidates"]
if "--all" not in sys.argv:
    cs = [c for c in cs if c["nontrivial"]]
cs.sort(key=lambda c: (not c["nontrivial"], c["shallow"], c["route"]))
for c in cs:
    u1, u2 = c["u1"], c["u2"]
    flags = " ".join(f for f, on in (("nontrivial", c["nontrivial"]), ("shallow", c["shallow"]),
                                     ("prints-back", c["roundTrip"])) if on)
    print(f"--- {c['route']} [{flags}] {u1['decl']}:{u1['kind']}:{u1['name']} / {u2['decl']}:{u2['kind']}:{u2['name']}")
    print("   ", c["statement"][:400].replace("\n", " "))
    print("    proof:", c["proof"][:200], "| lemmas:", ", ".join(c["lemmas"])[:200])
