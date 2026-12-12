#!/usr/bin/env python3
"""Markdown tables for docs/M1d.md from data/m1d/NAME/{corpus,compress,bound,census}.json.

usage: report.py NAME:LABEL...   (e.g. analysis:"Analysis I" archive:"Archive + Counterexamples")
"""
import json, os, statistics, sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "m1c"))
import compress as m1c  # noqa: E402

# the Mathlib baseline, from docs/M1c.md and docs/M4a.md (not rerun)
BASELINE = {"label": "Mathlib slice (M1c baseline)", "files": 123, "writtenTheorems": 3832,
            "excluded": 0, "theorems": 3832, "chars": 225402, "byShare": 35.3, "byCharShare": 53,
            "median": 38, "medianBy": 56, "after": 224482, "kept": 4, "kept2": 1,
            "net": -0.41, "bound": -1.22, "bound2": -0.40, "census": {
                "all": (865, 62.58), "3+": (262, 31.11), "cross": (88, 7.05)}}


def pct(a, b):
    return 100 * (a - b) / b if b else 0.0


def code(s):
    s = " ".join(s.split())
    return "`" + s.replace("`", "ˋ").replace("|", "\\|") + "`"


def load(name):
    d = os.path.join("data", "m1d", name)
    j = lambda f: json.load(open(os.path.join(d, f))) if os.path.exists(os.path.join(d, f)) else None
    return d, j("corpus.json"), j("compress.json"), j("bound.json"), j("census.json")


def bound_numbers(b):
    tot = sum(a["net"] for a in b["abstractions"])
    two = sum(a["net"] for a in b["abstractions"] if a["files"] >= 2)
    return len(b["abstractions"]), -100 * tot / b["before"], -100 * two / b["before"]


def member_median(d, corpus_list, census):
    files, thms = m1c.load(d, open(corpus_list).read().split())
    sizes = [thms[i].src_size for f in census["families"] for i in f["theoremIdx"]]
    return statistics.median(sizes) if sizes else 0


def main():
    corpora = [a.split(":", 1) for a in sys.argv[1:]]
    out = []
    p = out.append
    rows = []
    for name, label in corpora:
        d, c, r, b, cen = load(name)
        if c is None:
            continue
        row = {"name": name, "label": label, **c}
        if r:
            row.update(after=r["after"], net=pct(r["after"], r["before"]), kept=len(r["abstractions"]),
                       kept2=sum(1 for a in r["abstractions"] if a["files"] >= 2), lib=r["library"])
        if b:
            n, tot, two = bound_numbers(b)
            row.update(boundKept=n, bound=tot, bound2=two)
        if cen:
            row["census"] = cen
            row["memberMedian"] = member_median(d, f"scripts/m1d/{name}.txt", cen)
        rows.append(row)

    p("## Corpora\n")
    p("| corpus | files | written theorems | excluded (sorry) | proved | proof chars | `by` proofs | "
      "chars in `by` | median proof | median `by` proof |")
    p("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for x in rows + [BASELINE]:
        p(f"| {x['label']} | {x['files']} | {x['writtenTheorems']:,} | {x['excluded']:,} | "
          f"{x['theorems']:,} | {x['chars']:,} | {x['byShare']}% | {x['byCharShare']}% | "
          f"{x['median']:g} | {x['medianBy']:g} |")
    p("")
    for x in rows:
        if len(x["areas"]) > 1:
            p(f"**{x['label']}** by area:\n")
            p("| area | files | proved | excluded | proof chars | `by` | median | median `by` |")
            p("|---|---:|---:|---:|---:|---:|---:|---:|")
            for a, s in x["areas"].items():
                p(f"| {a} | {s['files']} | {s['theorems']:,} | {s['excluded']} | {s['chars']:,} | "
                  f"{s['byShare']}% | {s['median']:g} | {s['medianBy']:g} |")
            p("")

    p("## M1c results\n")
    p("| corpus | proved | before | after (incl. library) | net change | kept | kept, ≥ 2 files | "
      "bound | bound, ≥ 2 files |")
    p("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
    for x in rows + [BASELINE]:
        if "after" not in x:
            continue
        p(f"| {x['label']} | {x['theorems']:,} | {x['chars']:,} | {x['after']:,} | "
          f"{x['net']:+.2f}% | {x['kept']} | {x['kept2']} | {x.get('bound', 0):+.2f}% | "
          f"{x.get('bound2', 0):+.2f}% |")
    p("")

    p("## Census\n")
    for x in rows:
        cen = x.get("census")
        if not cen:
            continue
        p(f"### {x['label']}\n")
        p(f"{cen['writtenTheorems']:,} proved theorems; {cen['statements']:,} statements in IR; "
          f"{cen['buckets']} buckets, the largest {cen['largestBucket']}; {cen['pairsCompared']:,} "
          f"pairs compared. Median proof length of family members: **{x['memberMedian']:g}** "
          f"characters (Stage B runs only if ≥ 100).\n")
        p("| breakdown | families | theorems | % theorems | proof chars | % chars |")
        p("|---|---:|---:|---:|---:|---:|")
        for t in cen["table"]:
            if t["label"].startswith("hole kinds exactly"):
                continue
            b = "**" if t["label"] == "all families" else ""
            p(f"| {b}{t['label']}{b} | {t['families']} | {t['theorems']:,} | {t['theoremsPct']} | "
              f"{t['proofChars']:,} | {t['proofCharsPct']} |")
        p(f"\nFamily sizes: {', '.join(f'{s}: {n}' for s, n in cen['sizeHistogram'])}. "
          f"Theorems in families of 3 or more: {cen['theoremsInFamilies3Plus']} "
          f"({cen['theoremsInFamilies3PlusPct']}%).\n")
        p("| size | holes | files | members (first 4) | LGG |")
        p("|---:|---|---:|---|---|")
        for f in cen["families"][:8]:
            p(f"| {f['size']} | {', '.join(f['holeKinds'])} | {len(f['modules'])} | "
              f"{', '.join(code(m) for m in f['members'][:4])} | {code(f['lgg'][:80])} |")
        p("")

    for x in rows:
        d, c, r, b, cen = load(x["name"])
        if not r:
            continue
        p(f"## Top 20: {x['label']}\n")
        p("| # | abstraction | kept? | uses | proofs | files | saved (gross) | declaration | net |")
        p("|---:|---|---|---:|---:|---:|---:|---:|---:|")
        top = [(a, True) for a in r["abstractions"]]
        seen = set()
        for y in r["topRejected"]:
            if y["text"] not in seen:
                seen.add(y["text"])
                top.append((y, False))
        top = top[:20]
        for i, (a, kept) in enumerate(top, 1):
            if kept:
                p(f"| {i} | `{a['name']}` | yes | {a['uses']} | {a['proofs']} | {a['files']} | "
                  f"{a['saved']} | {a['declSize']} | {a['net']} |")
            else:
                p(f"| {i} | {code(a['text'][:90])} | no: {a['why']} | {a['uses']} | {a['proofs']} | "
                  f"{a['files']} | {a['gross']} | {a['declSize']} | {a['net']} |")
        p("\n```lean")
        for i, (a, kept) in enumerate(top, 1):
            p(f"-- {i}{'' if kept else ' (not kept)'}")
            p(a["decl"])
        p("```\n")
        for a in r["abstractions"][:20]:
            p(f"* `{a['name']}`: {', '.join(code(t) for t in a['theorems'][:8])}"
              + (" …" if len(a["theorems"]) > 8 else ""))
            for e in a["examples"][:1]:
                p(f"  * {e['module']}, `{e['theorem']}`: {code(e['before'][:160])} ⇒ {code(e['after'])}")
        fails = r.get("compileFailures", [])
        rounds = "; ".join(f"round {x['round']}: {x['candidates']} macros, {x['compiledFiles']} files "
                           f"compiled, {x['failedProofs']} rewritten proofs failed" for x in r["rounds"])
        p(f"\nCompile loop: {rounds}. Reverted in all: {len(fails)}.\n")
        for y in fails[:10]:
            p(f"- round {y['round']}, `{y['theorem']}`, {', '.join(y['macros'])}: {code(y['error'][:140])}")
        p("")
    print("\n".join(out))


if __name__ == "__main__":
    main()
