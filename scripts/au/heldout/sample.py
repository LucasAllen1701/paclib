#!/usr/bin/env python3
"""A1 held-out set, step 1: the file rule, fixed before any gold lemma is written (docs/A1.md §6).
From each corpus's C1 flags (scripts/c1/flag.py), skipping files under 500 flagged characters, the
files ranked 9 to 16 by flagged text: the 8 after the C1 sample (scripts/c1/files.txt), none of
which A1 has run on. Prints the list in the format of scripts/c1/files.txt.

usage: sample.py FLAGS_DIR [FIRST LAST]   (reads FLAGS_DIR/flags-{analysis,archive,compfiles}.json)

FIRST LAST (1-based ranks, default 9 16) give the extension of step 3: when the 24 files yield
fewer than 20 gold merges, the next rank of every corpus that has one is added, one rank at a time.
"""
import json, sys

d = sys.argv[1]
lo, hi = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (9, 16)
c1 = {l.split()[1] for l in open("scripts/c1/files.txt") if l.strip() and not l.startswith("#")}
if (lo, hi) == (9, 16):
    print("# A1 held-out sample, fixed by rule (scripts/au/heldout/sample.py) before any gold lemma was written.")
    print("# corpus module flaggedChars proofChars groups")
for c in ["analysis", "archive", "compfiles"]:
    files = [f for f in json.load(open(f"{d}/flags-{c}.json"))["files"] if f["flaggedChars"] >= 500]
    assert not c1 & {f["module"] for f in files[lo - 1:hi]}, "overlaps the C1 sample"
    for f in files[lo - 1:hi]:
        print(c, f["module"], f["flaggedChars"], f["proofChars"], len(f["groups"]))
