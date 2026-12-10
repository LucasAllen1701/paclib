#!/usr/bin/env python3
"""M4a report: the tables of docs/M4a.md from data/m4a/{census.json, gen/*.jsonl, selected.json,
mathlib.json}. Prints Markdown."""
import collections, glob, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "m1c"))
import compress as m1c  # noqa: E402

ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
DATA = os.path.join(ROOT, "data", "m4a")


def main():
    mods = open(os.path.join(ROOT, "scripts", "m1c", "corpus.txt")).read().split()
    files, thms = m1c.load(DATA, mods)
    by_name = {t.name: t for t in thms}
    src = {f.module: f.src for f in files}
    recs = {}
    for mod in mods:
        for line in open(os.path.join(DATA, f"{mod}.tactics.jsonl")):
            x = json.loads(line)
            recs[x["name"]] = x
    census = json.load(open(os.path.join(DATA, "census.json")))
    fams = census["families"]
    results = [json.loads(l) for p in sorted(glob.glob(os.path.join(DATA, "gen", "out*.jsonl")))
               for l in open(p)]
    sel = json.load(open(os.path.join(DATA, "selected.json")))
    sel_all = json.load(open(os.path.join(DATA, "selected-all.json")))
    mathlib = {}
    for name in ("mathlib.json", "mathlib-all.json"):
        if os.path.exists(os.path.join(DATA, name)):
            mathlib.update({m["genName"]: m for m in json.load(open(os.path.join(DATA, name)))})
    total = sum(t.src_size for t in thms)
    P = print

    # --- Stage B outcomes, per census family --------------------------------------------------
    by_fam = collections.defaultdict(list)
    for r in results:
        by_fam[r["id"]].append(r)

    def outcome(rs):
        whole = [r for r in rs if r["sub"] == 0][0]
        subs = [r for r in rs if r["sub"] > 0]
        if whole["ok"]:
            return "general theorem proved"
        if any(r["ok"] for r in subs):
            return "proved for a regrouped subfamily"
        st = whole["stage"]
        reason = whole["reason"].removeprefix("regrouped: ")
        if st == "same statement" or "renaming of variables" in reason:
            return "same statement (alias case)"
        if subs:
            return "statement only for subfamilies; no proof"
        if st == "proof":
            if "no proof: statement with 0 hypotheses" in reason and "[0 hyps]" not in reason:
                return "statement does not type-check"
            return "no proof"
        if "class hole" in reason:
            return "class hole (members' class contexts differ)"
        if "bound variable" in reason:
            return "hole over a bound variable"
        return f"other ({st})"

    oc = collections.Counter()
    oc_thm = collections.Counter()
    m4b = 0
    m4b_thm = 0
    for fid, rs in by_fam.items():
        o = outcome(rs)
        oc[o] += 1
        oc_thm[o] += fams[fid]["size"]
        if o in ("no proof", "statement only for subfamilies; no proof") and \
                "constant" in fams[fid]["holeKinds"]:
            m4b += 1
            m4b_thm += fams[fid]["size"]
    P("## Stage B outcomes (per Stage A family)\n")
    P("| outcome | families | theorems |")
    P("|---|---:|---:|")
    for o, n in oc.most_common():
        P(f"| {o} | {n} | {oc_thm[o]} |")
    P(f"| **total** | **{sum(oc.values())}** | **{sum(oc_thm.values())}** |\n")
    P(f"needs a construction (M4b): {m4b} families ({m4b_thm} theorems) with a constant hole "
      "and no proof of the general statement, even with up to 3 hypotheses\n")
    ok = [r for r in results if r["ok"]]
    P(f"general theorems proved: {len(ok)} (whole families {sum(r['sub'] == 0 for r in ok)}, "
      f"subfamilies {sum(r['sub'] > 0 for r in ok)}); proof methods "
      f"{dict(collections.Counter(r['proofMethod'] for r in ok))}; with hypotheses "
      f"{sum(1 for r in ok if r['hyps'])}")
    P(f"members closed by a one-line use: {sum(m['ok'] for r in ok for m in r['members'])} of "
      f"{sum(len(r['members']) for r in ok)}\n")
    priv = sum(1 for r in results if not r["ok"] and "Unknown identifier" in r["reason"])
    P(f"failures mentioning an unknown identifier (often a private lemma of the file, invisible "
      f"to the generalizer, which imports the file): {priv}\n")

    # --- selection ----------------------------------------------------------------------------
    kept = sel["families"]
    saved = sum(d["saving"] for d in kept)
    lib = sum(d["declSize"] for d in kept)
    P("## Selection\n")
    P(f"considered (proved, with a host file): {sel['considered']}; skipped {sel['skipped']}; "
      f"dropped {sel['dropped']}; rounds {sel['rounds']}; reverted members {len(sel['reverted'])}\n")
    P("| | M1b (terms) | M1c (tactics) | M4a (statements) |")
    P("|---|---:|---:|---:|")
    P(f"| corpus | slice | 225,402 | {total:,} |")
    P(f"| after, library included | | 224,482 | {total - saved:,} |")
    P(f"| net saving | −0.77% | −0.41% | −{100 * saved / total:.2f}% |")
    P(f"| learned entries kept | 7 lemmas | 4 macros | {len(kept)} general theorems |")
    P(f"| rewritten proofs | | 32 | {sum(len(d['uses']) for d in kept)} |\n")
    P(f"library (general theorems' full declarations): {lib:,} characters; rewritten members "
      f"before {sum(u[4] for d in kept for u in d['uses']):,} → after "
      f"{sum(u[5] for d in kept for u in d['uses']):,}\n")
    ge3 = [d for d in kept if len(d["uses"]) >= 3]
    files2 = [d for d in ge3 if len(d["files"]) >= 2]
    P(f"kept with ≥3 uses: {len(ge3)}; of those, used in ≥2 files: {len(files2)}; "
      f"kept depending on same-file lemmas: {sum(1 for d in kept if d['sameFileDeps'])}\n")

    # --- keep rule ignored ---
    al = sel_all["families"]
    s_all = sum(d["saving"] for d in al)
    P("## Keep rule ignored (validation of the pipeline, not the result)\n")
    P(f"{len(al)} general theorems placed and compiled in place with {sum(len(d['uses']) for d in al)} "
      f"rewritten members in {len({d['host'] for d in al})} files; dropped {sel_all['dropped']}; "
      f"reverted members {len(sel_all['reverted'])}")
    P(f"net: {s_all:+,} characters ({100 * s_all / total:+.2f}%); declarations {sum(d['declSize'] for d in al):,}; "
      f"members before {sum(u[4] for d in al for u in d['uses']):,} → after "
      f"{sum(u[5] for d in al for u in d['uses']):,}")
    P(f"with ≥3 uses: {sum(1 for d in al if len(d['uses']) >= 3)}; used in ≥2 files: "
      f"{sum(1 for d in al if len(d['files']) >= 2)}; depending on same-file lemmas: "
      f"{sum(1 for d in al if d['sameFileDeps'])} "
      f"({sorted({x for d in al for x in d['sameFileDeps']})[:12]}); with hypotheses: "
      f"{sum(1 for d in al if d['hyps'])}; tagged to_dual/to_additive: "
      f"{sum(1 for d in al if d['decl'].startswith('@['))}\n")

    # --- bar ----------------------------------------------------------------------------------
    pct = 100 * saved / total
    P("## Bar\n")
    P(f"* net saving ≥ 2%: {pct:.2f}% → {'yes' if pct >= 2 else 'no'}")
    P(f"* ≥ 10 kept, each used by ≥ 3 members: {len(ge3)} → {'yes' if len(ge3) >= 10 else 'no'}")
    P(f"* ≥ 3 of them used in ≥ 2 files: {len(files2)} → {'yes' if len(files2) >= 3 else 'no'}")
    P(f"* FAIL if net saving < 1% ({pct:.2f}%) or fewer than 5 kept ({len(kept)})\n")

    # --- alias bound --------------------------------------------------------------------------
    def stmt_size(name):
        x = recs[name]
        t = by_name[name]
        return m1c.size(src[t.module][x["sigStart"]:t.start].decode("utf-8"))
    kept_alias = sum(stmt_size(u[0]) for d in kept for u in d["uses"])
    proved_alias = sum(stmt_size(m["name"]) for r in ok for m in r["members"] if m["ok"])
    stage_a_alias = sum(stmt_size(n) for f in fams for n in f["members"]) - \
        sum(min(stmt_size(n) for n in f["members"]) for f in fams)
    P("## Alias bound (reported, not counted)\n")
    P(f"statement text of the rewritten members (kept): {kept_alias:,} characters "
      f"({100 * kept_alias / total:.2f}% of the proof-text corpus)")
    P(f"statement text of every member the generalizer closed: {proved_alias:,} "
      f"({100 * proved_alias / total:.2f}%)")
    P(f"all Stage A families, one member per family kept: {stage_a_alias:,} "
      f"({100 * stage_a_alias / total:.2f}%)\n")

    # --- top 20 -------------------------------------------------------------------------------
    top = kept if kept else al
    P(f"## Top 20 ({'kept' if kept else 'none kept: the proved ones, keep rule ignored'})\n")
    for i, d in enumerate(top[:20], 1):
        ml = mathlib.get(d["genName"])
        P(f"### {i}. `{d['genName']}`: {len(d['uses'])} uses in {len(d['files'])} file(s), "
          f"saves {d['saving']} (declaration {d['declSize']})\n")
        P(f"host `{d['host']}`; proof: {d['proofMethod']}; hypotheses "
          f"{[h[0] for h in d['hyps']]}; same-file lemmas {d['sameFileDeps'][:5]}"
          + (f"; Mathlib: name {ml['nameMatches']}, exact? {ml['exact']}" if ml else "") + "\n")
        P("```lean")
        P(d["decl"])
        P("```\n")
        for u in d["uses"]:
            P(f"* `{u[0]}` ({u[4]} → {u[5]}): `{m1c.collapse(u[3])}`")
        P("")


if __name__ == "__main__":
    main()
