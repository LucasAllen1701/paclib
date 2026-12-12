#!/usr/bin/env python3
"""C1 sample rule (SPEC §8, C1): from each corpus's flags (scripts/c1/flag.py), the 8 files with
the most flagged text, skipping files with under 500 flagged characters; plus the Euclid–Euler
calibration file. Prints the sample in the format of scripts/c1/files.txt.

usage: sample.py FLAGS_DIR   (reads FLAGS_DIR/flags-{analysis,archive,compfiles,euclid-euler}.json)
"""
import json, sys

d = sys.argv[1]
print("# C1 sample, fixed by rule (scripts/c1/flag.py; SPEC §8 C1) before any suggestion was made.")
print("# corpus module flaggedChars proofChars groups")
for c in ["analysis", "archive", "compfiles"]:
    files = [f for f in json.load(open(f"{d}/flags-{c}.json"))["files"] if f["flaggedChars"] >= 500]
    for f in files[:8]:
        print(c, f["module"], f["flaggedChars"], f["proofChars"], len(f["groups"]))
print("# calibration (reported separately, not counted)")
for f in json.load(open(f"{d}/flags-euclid-euler.json"))["files"]:
    if f["module"] == "CaseStudies.EuclidEuler.Original":
        print("euclid-euler", f["module"], f["flaggedChars"], f["proofChars"], len(f["groups"]))
