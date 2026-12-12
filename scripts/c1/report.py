#!/usr/bin/env python3
"""C1 tally (SPEC §8, C1): the per-file table and the decision bar, from data/c1/*.json.
Prints Markdown (used for docs/C1.md)."""
import collections, json

FILES = "scripts/c1/files.txt"


def status_kind(s):
    if s == "kept":
        return "kept"
    if s.startswith("compiles"):
        return "nopay"
    if s == "not attempted":
        return "na"
    return "est" if ("not compiled" in s or "estimated" in s) else "failed"


rows, lemmas = [], {}
tot = collections.Counter()
for line in open(FILES):
    if not line.strip() or line.startswith("#"):
        continue
    corpus, mod = line.split()[:2]
    r = json.load(open(f"data/c1/{mod}.json"))
    st = collections.Counter(status_kind(g["status"]) for g in r["groups"])
    for g in r["groups"]:
        if g["status"] == "kept":
            lemmas.setdefault((mod, g["lemma"]), (g.get("verdict"), []))[1].append(g["id"])
    res = r["result"]
    rows.append(dict(corpus=corpus, mod=mod, groups=len(r["groups"]), st=st, minutes=r["minutes"],
                     before=res["before"], after=res["after"], shrink=res["shrink"],
                     lemmas=len(res.get("lemmaChars", {}))))
    if corpus != "euclid-euler":
        tot.update(st)
        tot["groups"] += len(r["groups"])

print("| corpus | file | groups | kept | compiles, no pay | failed (compiled or tried) | failed (estimated) "
      "| new lemmas | before | after | shrink | minutes |")
print("|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|")
for x in rows:
    s = x["st"]
    print(f"| {x['corpus']} | {x['mod']} | {x['groups']} | {s['kept']} | {s['nopay']} | {s['failed']} | "
          f"{s['est']} | {x['lemmas']} | {x['before']} | {x['after']} | {100 * x['shrink']:.1f}% | {x['minutes']} |")

sample = [x for x in rows if x["corpus"] != "euclid-euler"]
att = tot["groups"] - tot["na"]
comp = tot["kept"] + tot["nopay"]
n10 = sum(x["shrink"] >= 0.10 for x in sample)
n5 = sum(x["shrink"] >= 0.05 for x in sample)
kept = {k: v for k, v in lemmas.items() if not k[0].startswith("CaseStudies")}
verd = collections.Counter(v for v, _ in kept.values())
good = verd["mathematics"] + verd["proof technique"]
print()
print(f"- files: {len(sample)}; groups flagged: {tot['groups']}; attempted: {att}")
print(f"- groups: kept {tot['kept']}, compiles but does not pay {tot['nopay']}, failed after trying "
      f"{tot['failed']}, failed by estimate (not compiled) {tot['est']}")
print(f"- files shrinking >= 10%: {n10}; >= 5%: {n5}")
print(f"- groups with a compiling suggestion: {comp}/{att} attempted = {100 * comp / att:.1f}% "
      f"(all flagged: {comp}/{tot['groups']} = {100 * comp / tot['groups']:.1f}%)")
print(f"- kept lemmas: {len(kept)}; " + ", ".join(f"{k} {v}" for k, v in sorted(verd.items()))
      + f"; mathematics or proof technique {good}/{len(kept)} = {100 * good / len(kept):.0f}%")
med = sorted(x["shrink"] for x in sample)[len(sample) // 2 - 1: len(sample) // 2 + 1]
print(f"- median shrink: {100 * sum(med) / 2:.2f}%; total minutes: {sum(x['minutes'] for x in sample)}")
passed = n10 >= 8 and comp / att >= 0.5 and good / len(kept) >= 0.5
failed = n5 < 4 or comp / att < 0.25
print(f"- **verdict: {'PASS' if passed else 'FAIL' if failed else 'INCONCLUSIVE'}**"
      f" (FAIL if fewer than 4 files shrink >= 5% [{n5}] or fewer than a quarter of the attempted"
      f" groups get a compiling suggestion [{100 * comp / att:.1f}%])")
hi = (comp + tot["est"]) / att
print(f"- sensitivity: if every estimated group had compiled, the share would be "
      f"{comp + tot['est']}/{att} = {100 * hi:.1f}%")
