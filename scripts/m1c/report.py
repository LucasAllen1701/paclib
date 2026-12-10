#!/usr/bin/env python3
"""Markdown tables for docs/M1c.md from data/m1c/compress.json (written by compress.py)."""
import json, sys


def pct(a, b):
    return f"{100 * (a - b) / b:+.2f}%" if b else "0%"


def code(s):
    s = " ".join(s.split())
    return "`" + s.replace("`", "ˋ").replace("|", "\\|") + "`"


def main():
    r = json.load(open(sys.argv[1] if len(sys.argv) > 1 else "data/m1c/compress.json"))
    out = []
    p = out.append
    p("## Totals\n")
    p("| | characters |")
    p("|---|---:|")
    p(f"| proofs before | {r['before']:,} |")
    p(f"| proofs after | {r['afterProofs']:,} |")
    p(f"| learned library (declarations) | {r['library']:,} |")
    p(f"| **after, total** | **{r['after']:,}** ({pct(r['after'], r['before'])}) |\n")
    p("## Per file\n")
    p("| file | theorems | rewritten | before | after |")
    p("|---|---:|---:|---:|---:|")
    for f in r["files_"]:
        mark = "**" if f["rewritten"] else ""
        p(f"| {mark}{f['module'].removeprefix('Mathlib.')}{mark} | {f['theorems']} | {f['rewritten']} | "
          f"{f['before']:,} | {f['after']:,} |")
    p("")
    p("## Top 20\n")
    p("| # | abstraction | kept? | uses | proofs | files | saved (gross) | declaration | net |")
    p("|---:|---|---|---:|---:|---:|---:|---:|---:|")
    rows = [(a, True) for a in r["abstractions"]]
    seen = set()
    for x in r["topRejected"]:
        if x["text"] in seen:
            continue
        seen.add(x["text"])
        rows.append((x, False))
    rows = rows[:20]
    for i, (a, kept) in enumerate(rows, 1):
        if kept:
            p(f"| {i} | `{a['name']}` | yes | {a['uses']} | {a['proofs']} | {a['files']} | {a['saved']} | "
              f"{a['declSize']} | {a['net']} |")
        else:
            p(f"| {i} | {code(a['text'][:90])} | no: {a['why']} | {a['uses']} | {a['proofs']} | "
              f"{a['files']} | {a['gross']} | {a['declSize']} | {a['net']} |")
    p("\n```lean")
    for i, (a, kept) in enumerate(rows, 1):
        p(f"-- {i}{'' if kept else ' (not kept)'}")
        p(a["decl"])
    p("```\n")
    p("## Compile failures\n")
    for x in r.get("compileFailures", []):
        p(f"- round {x['round']}, `{x['theorem']}` ({x['module']}), {', '.join(x['macros'])}: "
          f"{code(x['error'][:160])}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
