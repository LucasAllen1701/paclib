#!/usr/bin/env python3
"""C1 flagger: groups of repeated proof structure, per file (SPEC §8, C1).

Reuses existing code only:
  * the M1d extraction (DATA/MODULE.tactics.jsonl, proved theorems) and M1c's loader and size
    metric (`scripts/m1c/compress.py`: `load`, `size`, `sequence_candidates`);
  * the M4a Stage A census of the same corpus (DATA/census.json).

Groups:
  (a) family: the members of one census family that lie in one file (2 or more there);
  (b) sequence: an M1c sequence candidate (default M1c settings: windows of 1-6 tactics, up to 3
      identifier parameters) with 2 or more non-overlapping occurrences in one file, two in one
      proof allowed, each occurrence at least 80 characters (M1c metric). Overlapping candidates
      are resolved greedily by total flagged characters (largest first), as M1c resolves
      overlapping uses. A sequence group whose occurrences all lie in the proofs of one family
      group of the same file is merged into that family group.

A file's score is the size (M1c metric) of its flagged text: the union of the family members'
proofs and the sequence occurrences.

Usage: flag.py --data DATA --corpus LIST --out OUT.json
"""
import argparse, collections, json, os, sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "m1c"))
import compress as m1c  # noqa: E402

MIN_OCC = 80


def merged_size(f, spans):
    spans = sorted(spans)
    out, cur = 0, None
    for s, e in spans:
        if cur and s <= cur[1]:
            cur[1] = max(cur[1], e)
        else:
            if cur:
                out += m1c.size(m1c.bslice(f, *cur))
            cur = [s, e]
    if cur:
        out += m1c.size(m1c.bslice(f, *cur))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", required=True)
    ap.add_argument("--corpus", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    modules = open(args.corpus).read().split()
    files, thms = m1c.load(args.data, modules)
    by_name = {}
    for t in thms:
        by_name.setdefault(t.name, t)
    census = json.load(open(os.path.join(args.data, "census.json")))

    groups = collections.defaultdict(list)   # module -> [group]
    # (a) census families, split by file
    for fi, fam in enumerate(census["families"]):
        per = collections.defaultdict(list)
        for n in fam["members"]:
            t = by_name.get(n)
            if t is not None:
                per[t.module].append(t)
        for mod, ts in per.items():
            if len(ts) >= 2:
                groups[mod].append({
                    "kind": "family", "family": fi, "lgg": fam["lgg"],
                    "crossFile": fam["crossFile"], "familySize": fam["size"],
                    "members": [t.name for t in ts],
                    "spans": [[t.start, t.stop] for t in ts],
                    "chars": sum(t.src_size for t in ts)})

    # (b) sequence candidates with >= 2 occurrences in one file
    seq = m1c.sequence_candidates(files, 6, False, 3)
    by_mod = {f.module: f for f in files}
    pool = []
    for c in seq.values():
        per = collections.defaultdict(list)
        for (t, s, e, a, text) in c.occs:
            if m1c.size(text) >= MIN_OCC:
                per[t.module].append((t, s, e, text))
        for mod, occs in per.items():
            occs.sort(key=lambda o: o[1])
            keep, last = [], -1
            for o in occs:                      # non-overlapping occurrences
                if o[1] >= last:
                    keep.append(o)
                    last = o[2]
            if len(keep) >= 2:
                pool.append((sum(m1c.size(o[3]) for o in keep), mod, keep))
    pool.sort(key=lambda p: (-p[0], p[1], p[2][0][1]))
    taken = collections.defaultdict(list)      # module -> [(s, e)]
    for score, mod, occs in pool:
        occs = [o for o in occs if all(o[2] <= a or o[1] >= b for a, b in taken[mod])]
        if len(occs) < 2:
            continue
        for o in occs:
            taken[mod].append((o[1], o[2]))
        g = {"kind": "sequence", "text": m1c.collapse(occs[0][3]),
             "occurrences": [{"theorem": o[0].name, "start": o[1], "stop": o[2]} for o in occs],
             "spans": [[o[1], o[2]] for o in occs],
             "theorems": sorted({o[0].name for o in occs}),
             "chars": sum(m1c.size(o[3]) for o in occs)}
        host = None
        for fg in groups[mod]:
            if fg["kind"] == "family" and all(
                    any(a <= s and e <= b for a, b in fg["spans"]) for s, e in g["spans"]):
                host = fg
                break
        if host is not None:
            host.setdefault("mergedSequences", []).append(g["text"])
        else:
            groups[mod].append(g)

    out = []
    for f in files:
        gs = groups.get(f.module, [])
        spans = [sp for g in gs for sp in g["spans"]]
        out.append({"module": f.module, "theorems": len(f.thms),
                    "proofChars": sum(t.src_size for t in f.thms),
                    "flaggedChars": merged_size(f, spans) if spans else 0,
                    "families": sum(g["kind"] == "family" for g in gs),
                    "sequences": sum(g["kind"] == "sequence" for g in gs),
                    "groups": gs})
    out.sort(key=lambda r: (-r["flaggedChars"], r["module"]))
    json.dump({"data": args.data, "files": out}, open(args.out, "w"), indent=1, ensure_ascii=False)
    print(f"{len(files)} files, {sum(1 for r in out if r['groups'])} with groups, "
          f"{sum(len(r['groups']) for r in out)} groups")
    for r in out[:12]:
        print(f"  {r['flaggedChars']:7d} / {r['proofChars']:7d}  {r['families']:3d} fam "
              f"{r['sequences']:3d} seq  {r['module']}")


if __name__ == "__main__":
    main()
