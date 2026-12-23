#!/usr/bin/env python3
"""A1 held-out set, step 1: the file rule, fixed before any gold lemma is written (docs/A1.md §6).
From each corpus's C1 flags (scripts/c1/flag.py), skipping files under 500 flagged characters, the
files ranked 9 to 16 by flagged text: the 8 after the C1 sample (scripts/c1/files.txt), none of
which A1 has run on. Prints the list in the format of scripts/c1/files.txt.

usage: sample.py FLAGS_DIR   (reads FLAGS_DIR/flags-{analysis,archive,compfiles}.json)
"""
import json, sys

d = sys.argv[1]
c1 = {l.split()[1] for l in open("scripts/c1/files.txt") if l.strip() and not l.startswith("#")}
print("# A1 held-out sample, fixed by rule (scripts/au/heldout/sample.py) before any gold lemma was written.")
print("# corpus module flaggedChars proofChars groups")
for c in ["analysis", "archive", "compfiles"]:
    files = [f for f in json.load(open(f"{d}/flags-{c}.json"))["files"] if f["flaggedChars"] >= 500]
    assert not c1 & {f["module"] for f in files[8:16]}, "overlaps the C1 sample"
    for f in files[8:16]:
        print(c, f["module"], f["flaggedChars"], f["proofChars"], len(f["groups"]))
