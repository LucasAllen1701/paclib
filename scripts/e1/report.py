#!/usr/bin/env python3
"""E1 Stage A: summarize the census (data/e1/MODULE.json) against the stop rule in SPEC §8 (E1).

Stop rule (E1 is FAIL after Stage A) if any of:
  1. on Euclid-Euler, no non-trivial generalization covers the sigma step of both `Euclid` and
     `Euler` (sigma (2 ^ k * y) in terms of sigma y, under any sufficient hypothesis);
  2. fewer than 6 of the 24 files have a non-trivial generalization proved by route (a) or (b);
  3. fewer than 25% of existing steps are closed by one automation call.

A generalization counts for (1) and (2) when it is proved (route a or b) and the instance it was not
lifted from is an instance of its conclusion ("covered"). The gold-set coverage is reported, not
judged: a C1 gold lemma (kept, verdict mathematics or proof technique) is "touched" when some
counted cluster has instances in at least two of its group's members.

usage: report.py [--md FILE]   (prints a summary; with --md also writes a Markdown table)
"""
import argparse, glob, json, os, re, sys

CAL = "CaseStudies.EuclidEuler.Original"
# Amendment (2026-12-13, decided by the project owner): the largest file was left out after its
# census had run for over an hour; the stop rule is applied to the other 23 files.
EXCLUDED = {"Analysis.MeasureTheory.Section_1_2_1"}
SIGMA = re.compile(r"\(σ 1\) \(2 \^ (\w+) \* (\w+)\) = .*\(σ 1\) \2$", re.S)


def load():
    sample = []
    for line in open("scripts/c1/files.txt"):
        if line.startswith("#") or not line.strip():
            continue
        c, m = line.split()[:2]
        if m not in EXCLUDED:
            sample.append((c, m))
    out = {}
    for c, m in sample:
        p = f"data/e1/{m}.json"
        out[m] = (c, json.load(open(p)) if os.path.exists(p) else None)
    return out


def counted(cl):
    return cl["route"] != "none" and cl["covered"]


def gold():
    g = {}
    for f in glob.glob("data/c1/*.json"):
        d = json.load(open(f))
        for grp in d["groups"]:
            if grp.get("status") == "kept" and grp.get("verdict") in ("mathematics", "proof technique"):
                ms = grp.get("members") or grp.get("theorems") or []
                g.setdefault(d["module"], {}).setdefault(grp["lemma"], []).append(ms)
    return g


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--md")
    ap.add_argument("--json")
    a = ap.parse_args()
    data = load()
    gl = gold()
    rows = []
    tot = dict(tried=0, closed=0, grind=0, simp=0, steps=0, nested=0, hoist=0, hoistForall=0, lift=0,
               thms=0, tac=0, hform=0, clusters=0, counted=0, deep=0, distinct=0, distinctDeep=0, capped=0, files_counted=0, files_deep=0, missing=0)
    gold_total = gold_touched = 0
    sigma_ok = None
    for m, (c, d) in data.items():
        if d is None:
            rows.append((c, m, None))
            if m != CAL:
                tot["missing"] += 1
            continue
        cls = d["clusterList"]
        cnt = [x for x in cls if counted(x)]
        decls = lambda x: {i["decl"] for i in x["instances"]}
        if m == CAL:
            sigma_ok = sorted([x for x in cnt if {"Euclid", "Euler"} <= {s.split(".")[-1] for s in decls(x)}
                        and SIGMA.search(x["statement"].replace("\n", " ").strip())], key=lambda x: "2 ^ (" not in x["statement"])
        touched = []
        for lemma, groups in gl.get(m, {}).items():
            hit = False
            for members in groups:
                ms = {mm.split(".")[-1] for mm in members}
                need = min(2, len(ms))
                hit = hit or (need > 0 and any(len(ms & {s.split(".")[-1] for s in decls(x)}) >= need for x in cnt))
            touched.append((lemma, hit))
        r = dict(corpus=c, module=m, seconds=d["seconds"], theorems=d["theorems"],
                 tactic=d["tacticTheorems"], hform=d["hform"], steps=sum(d["steps"].values()),
                 nested=d["nested"], hoist=d["hoist"], hoistForall=d["hoistForall"], lift=d["liftOuter"],
                 tried=d["closureTried"], closed=d["closedEither"], grind=d["closedGrind"],
                 simp=d["closedSimp"], clusters=d["clusters"], attempted=d["clustersAttempted"],
                 distinct=len({" ".join(x["statement"].split()) for x in cnt}),
                 distinctDeep=len({" ".join(x["statement"].split()) for x in cnt if not x.get("shallow")}),
                 capped=d["clusters"] > d["clustersAttempted"],
                 counted=len(cnt), deep=sum(1 for x in cnt if not x.get("shallow")), a=sum(1 for x in cnt if x["route"] == "a"),
                 b=sum(1 for x in cnt if x["route"].startswith("b")),
                 gold=len(touched), goldTouched=sum(h for _, h in touched), elabErrors=d["elabErrors"])
        rows.append((c, m, r))
        if m == CAL:
            continue
        gold_total += r["gold"]
        gold_touched += r["goldTouched"]
        for k, k2 in [("tried", "tried"), ("closed", "closed"), ("grind", "grind"), ("simp", "simp"),
                      ("steps", "steps"), ("nested", "nested"), ("hoist", "hoist"),
                      ("hoistForall", "hoistForall"), ("lift", "lift"), ("thms", "theorems"),
                      ("tac", "tactic"), ("hform", "hform"), ("clusters", "clusters"), ("counted", "counted"), ("deep", "deep"), ("distinct", "distinct"), ("distinctDeep", "distinctDeep"), ("capped", "capped")]:
            tot[k] += r[k2]
        tot["files_counted"] += 1 if r["counted"] > 0 else 0
        tot["files_deep"] += 1 if r["deep"] > 0 else 0
    share = tot["closed"] / tot["tried"] if tot["tried"] else 0
    c1 = bool(sigma_ok)
    c2 = tot["files_counted"] >= 6
    c3 = share >= 0.25
    print(f"{'module':45} {'thm':>4} {'H':>3} {'steps':>5} {'nest':>4} {'closed':>9} {'clus':>5} {'cnt':>4} {'gold':>5} {'s':>6}")
    for c, m, r in rows:
        if r is None:
            print(f"{m:45} (missing)")
            continue
        print(f"{m:45} {r['theorems']:4} {r['hform']:3} {r['steps']:5} {r['nested']:4} "
              f"{r['closed']:4}/{r['tried']:<4} {r['clusters']:5} {r['counted']:4} {r['goldTouched']:2}/{r['gold']:<2} {r['seconds']:6.0f}")
    print()
    print(f"{len(data) - 1} files: {tot['thms']} theorems ({tot['tac']} tactic proofs), {tot['hform']} already in H-form")
    print(f"steps: {tot['steps']}; nested {tot['nested']} (hoist {tot['hoist']}, hoist under ∀ {tot['hoistForall']}, lift {tot['lift']})")
    print(f"closure: {tot['closed']}/{tot['tried']} = {100*share:.1f}% (grind {tot['grind']}, simp {tot['simp']})")
    print(f"generalizations counted: {tot['counted']} of {tot['clusters']} clusters; files with one: {tot['files_counted']}")
    print(f"  not shallow (no lemma-free grind/simp closes them): {tot['deep']}; files with one: {tot['files_deep']}")
    print(f"  distinct statements: {tot['distinct']} ({tot['distinctDeep']} not shallow); files that hit the cluster cap: {tot['capped']}")
    print(f"gold lemmas touched: {gold_touched}/{gold_total}; files missing: {tot['missing']}")
    print()
    print(f"stop rule 1 (Euclid-Euler sigma step): {'met' if c1 else 'MISSED'}"
          + (f" — {sigma_ok[0]['statement'].replace(chr(10), ' ')}" if c1 else ""))
    print(f"stop rule 2 (≥ 6 files): {'met' if c2 else 'TRIGGERED'} ({tot['files_counted']})")
    print(f"stop rule 3 (≥ 25% closed): {'met' if c3 else 'TRIGGERED'} ({100*share:.1f}%)")
    verdict = "continue to Stage B" if (c1 and c2 and c3 and tot["missing"] == 0) else (
        "incomplete" if tot["missing"] else "FAIL (stop rule)")
    print(f"Stage A: {verdict}")
    if a.json:
        rb = sum(r["b"] for _, m, r in rows if r and m != CAL)
        json.dump(dict(tot, share=share, gold_touched=gold_touched, gold_total=gold_total, route_b=rb,
                       stop1=c1, stop2=c2, stop3=c3, verdict=verdict), open(a.json, "w"), indent=1)
    if a.md:
        with open(a.md, "w") as f:
            f.write("| file | theorems | in H-form | steps | nested (hoist / ∀ / lift) | closed by one call | clusters | counted (a / b) | not shallow | gold touched |\n")
            f.write("|---|---:|---:|---:|---|---:|---:|---|---:|---:|\n")
            for c, m, r in rows:
                if r is None:
                    f.write(f"| `{m}` | missing | | | | | | | | |\n")
                    continue
                pct = f"{100*r['closed']/r['tried']:.0f}%" if r["tried"] else "–"
                f.write(f"| `{m}` | {r['theorems']} | {r['hform']} | {r['steps']} | {r['nested']} ({r['hoist']} / {r['hoistForall']} / {r['lift']}) | "
                        f"{r['closed']}/{r['tried']} ({pct}) | {r['clusters']} | {r['counted']} ({r['a']} / {r['b']}) | {r['deep']} | {r['goldTouched']}/{r['gold']} |\n")


if __name__ == "__main__":
    main()
