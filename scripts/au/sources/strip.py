#!/usr/bin/env python3
"""Copy a project's Lean files without the keywords of Lean's module system (`module`, `public`, `@[expose]`),
so that the H-form tool can read and compile them (scripts/hform/run.py). Only the copy changes.

usage: strip.py SOURCE_DIR TARGET_DIR FOLDER...    (folders are relative to SOURCE_DIR)
"""
import os, re, sys

src, dst, folders = sys.argv[1], sys.argv[2], sys.argv[3:]
n = 0
for folder in folders:
    for d, _, fs in os.walk(os.path.join(src, folder)):
        for f in fs:
            if not f.endswith(".lean"):
                continue
            p = os.path.join(d, f)
            t = open(p, encoding="utf-8").read()
            t = re.sub(r"^module\s*$", "", t, count=1, flags=re.M)
            t = re.sub(r"^(?:public |meta |private )*import (?:all )?", "import ", t, flags=re.M)
            t = re.sub(r"^@\[expose\]\s+", "", t, flags=re.M).replace("@[expose, ", "@[")
            t = re.sub(r"^public (?=(?:noncomputable |meta |unsafe )*(?:section|theorem|lemma|def|abbrev|instance|structure|class|inductive)\b)",
                       "", t, flags=re.M)
            q = os.path.join(dst, os.path.relpath(p, src))
            os.makedirs(os.path.dirname(q), exist_ok=True)
            open(q, "w", encoding="utf-8").write(t)
            n += 1
print(f"{n} files")
