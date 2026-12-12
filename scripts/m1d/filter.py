#!/usr/bin/env python3
"""M1d: keep only proved theorems, and describe the corpus.

Reads RAW/MODULE.tactics.jsonl (written by `lake exe paclib tactics`) for every module of the
corpus list and writes OUT/MODULE.tactics.jsonl without the theorems whose axioms include `sorryAx`
(their own proof has a `sorry`, or they depend on a sorried declaration; the extractor records this
as `sorry`). M1c and the M4a census then read OUT. Also writes OUT/corpus.json: files, theorems,
proved theorems, excluded theorems, proof characters (M1c metric), share of `by` proofs, and median
proof length (all proofs, and `by` proofs), overall and per area (the first two module components).

usage: filter.py CORPUS_LIST RAW OUT
"""
import collections, json, os, statistics, sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "m1c"))
import imports as impgraph  # noqa: E402
from compress import size  # noqa: E402


def stats(rows):
    by = [r for r in rows if r["isBy"]]
    chars = sum(r["size"] for r in rows)
    return {
        "theorems": len(rows),
        "chars": chars,
        "byShare": round(100 * len(by) / len(rows), 1) if rows else 0,
        "byCharShare": round(100 * sum(r["size"] for r in by) / chars, 1) if chars else 0,
        "median": statistics.median([r["size"] for r in rows]) if rows else 0,
        "medianBy": statistics.median([r["size"] for r in by]) if by else 0,
    }


def area(mod):
    return ".".join(mod.split(".")[:2]) if mod.count(".") >= 2 else mod.split(".")[0]


def main():
    corpus, raw, out = sys.argv[1:4]
    mods = open(corpus).read().split()
    os.makedirs(out, exist_ok=True)
    proved, excluded, unknown, missing = [], [], [], []
    for m in mods:
        p = os.path.join(raw, f"{m}.tactics.jsonl")
        log = os.path.join(raw, f"{m}.log")
        if not os.path.exists(p) or " 0 elaboration errors" not in open(log).read():
            missing.append(m)
            continue
        src = open(impgraph.source(m), "rb").read()
        keep = []
        for line in open(p, encoding="utf-8"):
            r = json.loads(line)
            row = {"module": m, "name": r["name"], "isBy": r["isBy"],
                   "size": size(src[r["start"]:r["stop"]].decode("utf-8"))}
            if r.get("sorry") is None:
                # constant not found: fall back to the text (a `sorry` token in the proof)
                unknown.append(r["name"])
                r["sorry"] = any(t[2] == "sorry" for t in r["toks"])
            if r["sorry"]:
                excluded.append(row)
            else:
                proved.append(row)
                keep.append(line)
        open(os.path.join(out, f"{m}.tactics.jsonl"), "w", encoding="utf-8").writelines(keep)
    if missing:
        sys.exit(f"no clean extraction for {len(missing)} modules: {missing[:5]}")
    areas = collections.defaultdict(lambda: ([], []))
    for r in proved:
        areas[area(r["module"])][0].append(r)
    for r in excluded:
        areas[area(r["module"])][1].append(r)
    files_by_area = collections.Counter(area(m) for m in mods)
    res = {
        "files": len(mods),
        "writtenTheorems": len(proved) + len(excluded),
        "excluded": len(excluded),
        "excludedOwnSorry": None,  # filled below
        "sorryUnknown": len(unknown),
        **stats(proved),
        "areas": {a: {"files": files_by_area[a], "excluded": len(x), **stats(p)}
                  for a, (p, x) in sorted(areas.items())},
    }
    # how many excluded theorems have a `sorry` in their own proof (the rest depend on one)
    own = 0
    for m in mods:
        for line in open(os.path.join(raw, f"{m}.tactics.jsonl"), encoding="utf-8"):
            r = json.loads(line)
            if r.get("sorry") and any(t[2] == "sorry" for t in r["toks"]):
                own += 1
    res["excludedOwnSorry"] = own
    json.dump(res, open(os.path.join(out, "corpus.json"), "w"), indent=1)
    print(f"{res['files']} files, {res['writtenTheorems']} written theorems, "
          f"{len(excluded)} excluded (sorry; {own} in their own proof), {len(proved)} proved, "
          f"{res['chars']} characters, {res['byShare']}% by, median {res['median']} "
          f"(by: {res['medianBy']})")


if __name__ == "__main__":
    main()
