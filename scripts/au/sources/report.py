#!/usr/bin/env python3
"""Sort the groups that `scripts/au/a5/cross.py` writes, for the page docs/antiunifier-runs.md.

Counts the statements that several places of the projects PROJECT share, by how they repeat:
  theorem  at least one member is a theorem, and the others are steps that call it
  short    every proof is short (term size at most 60)
  inside   every member is a step of one and the same proof
  again    the statement is really proved more than once
`--other NAME` names the project whose lemmas count as "already in paclib".

usage: report.py CROSS.json --project PROJECT... [--other NAME] [--print KIND]
"""
import argparse, collections, json

SHORT = 60


def kind(ms):
    own = [m for m in ms if m["size"] > SHORT]
    if not own:
        return "short"
    if len(own) == 1:
        return "theorem"
    return "inside" if len({(m["mod"], m["decl"]) for m in ms}) == 1 else "again"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("file")
    ap.add_argument("--project", nargs="+", required=True)
    ap.add_argument("--other")
    ap.add_argument("--print", dest="show")
    a = ap.parse_args()
    n = collections.Counter()
    for g in json.load(open(a.file))["groups"]:
        ms = [m for m in g["members"] if m["project"] in a.project]
        if len(ms) < 2:
            continue
        k, lib = kind(ms), "Mathlib only" if g["lib"] else "own definitions"
        have = any(m["project"] == a.other for m in g["members"])
        n[k, lib, have] += 1
        if a.show == k:
            print(g["display"].replace("\n", " ")[:300])
            for m in ms:
                print("   ", m["mod"], m["kind"], m["decl"], m["size"])
    for (k, lib, have), c in sorted(n.items()):
        print(f"{c:4} {k:8} {lib:16}{' in ' + a.other if have else ''}")
    print(f"{sum(n.values()):4} in all")


if __name__ == "__main__":
    main()
