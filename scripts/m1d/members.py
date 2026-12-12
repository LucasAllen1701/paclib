#!/usr/bin/env python3
"""M1d: median proof length (M1c metric) of the members of the M4a census families.
usage: members.py DATA CORPUS_LIST   (reads DATA/census.json; prints the median, 0 if none)"""
import json, os, statistics, sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "m1c"))
import compress as m1c  # noqa: E402

data, corpus = sys.argv[1:3]
files, thms = m1c.load(data, open(corpus).read().split())
census = json.load(open(os.path.join(data, "census.json")))
sizes = [thms[i].src_size for f in census["families"] for i in f["theoremIdx"]]
print(f"{statistics.median(sizes):g}" if sizes else "0")
