#!/usr/bin/env python3
"""A1 held-out set, step 3: copy each gold lemma's statement (its header, up to `:=`) from the
gold working copy (.lake/heldout/gold/PATH.lean, made by gold.py) into scripts/au/heldout/gold/MODULE.json,
and print the gold list.

usage: statements.py
"""
import glob, json, re

DECL = r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma)\s+{}[\s:(\[{{]"

seen = []
for p in sorted(glob.glob("scripts/au/heldout/gold/*.json")):
    d = json.load(open(p, encoding="utf-8"))
    src = None
    for g in d["groups"]:
        if g["verdict"] != "merge":
            continue
        if src is None:
            src = open(".lake/heldout/gold/" + d["module"].replace(".", "/") + ".lean", encoding="utf-8").read()
        # the lemma may be declared inside its namespace, under its last component
        m = re.search(DECL.format(re.escape(g["lemma"])), src, re.M) or \
            re.search(DECL.format(re.escape(g["lemma"].split(".")[-1])), src, re.M)
        assert m, (d["module"], g["lemma"])
        end = src.index(":=", m.start())
        g["statement"] = " ".join(src[m.start():end].split())
        if (d["module"], g["lemma"]) not in [s[:2] for s in seen]:
            seen.append((d["module"], g["lemma"], g["statement"]))
    json.dump(d, open(p, "w", encoding="utf-8"), indent=1, ensure_ascii=False)
for i, (mod, _, st) in enumerate(seen, 1):
    print(f"{i:2}. {mod}: {st}")
