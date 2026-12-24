#!/usr/bin/env python3
"""A1: the antiunifier's results against SPEC §8's bar (criteria (2)–(5), the gate).

Reads data/a1/lemmas/MODULE.json and the rewritten working copies (.lake/e1/src), and reports per
file and in total:

* the gate: elaboration errors, changed statements, theorems that left H-form (must be none);
* lemmas kept, their uses (in theorems, and in other lemmas' proofs), the share used only once
  (criterion 5), the proof calls;
* criterion (2) on Euclid–Euler: `σ (2 ^ k) = mersenne (k + 1)` and
  `σ (2 ^ k * y) = mersenne (k + 1) * σ y` (under coprimality) each follow from the kept lemmas by
  `simpa [mersenne] using L …` or a call with them;
* gold-set recall (criterion 3, reported here): a C1 gold lemma of the file counts when a call
  with the kept lemmas (`grind [L…]` or `simp [L…]`, or `apply L <;> grind` for a lemma whose
  premises have another form) proves its statement and the same call without them does not (so
  a lemma the call proves alone is not counted).

A2 (`--a2`, merge-only): reads data/a2/lemmas instead, on the 6 development files, and counts
recall against the 10 C1 merges only (the development set, docs/A1.md §6); the 3 C1 lemmas that
generalize rather than merge are left out.

usage: bar.py [MODULE…] [--a2] [--json FILE]
"""
import argparse, json, os, re, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, os.path.join(HERE, "..", "e1"))
import work  # noqa: E402
import batch  # noqa: E402
import bar as e1bar  # noqa: E402

ROOT = ".lake/e1/src"
EE = "CaseStudies.EuclidEuler.Original"
BATCH1 = [EE, "Analysis.Misc.erdos_613", "Analysis.MeasureTheory.Section_1_3_1",
          "Analysis.MeasureTheory.Notation", "Archive.Imo.Imo2019Q2", "Archive.Imo.Imo2024Q5",
          "Archive.Wiedijk100Theorems.BallotProblem", "Compfiles.Imo2016P2", "Compfiles.Usa2020P2"]
BATCH2 = ["Analysis.Section_11_8", "Analysis.MeasureTheory.Section_1_3_5", "Analysis.MeasureTheory.Section_1_1_1",
          "Archive.Imo.Imo2001Q5", "Counterexamples.Phillips", "Counterexamples.AharoniKorman",
          "Compfiles.Imo1990P5", "Compfiles.Usa2018P6"]
# held out until piece 5
BATCH3 = ["Analysis.MeasureTheory.Section_1_3_2", "Archive.Imo.Imo2024Q3", "Counterexamples.GrothendieckPower",
          "Compfiles.Imo2023P2", "Compfiles.Imo2009P6", "Compfiles.Usa2014P4", "Compfiles.Imo2025P6"]
# A2: the development set, the 10 merges of C1 (docs/A1.md §6)
DEV = {"Analysis.MeasureTheory.Section_1_3_2": ["tsum_two_mul_third_pow_tail", "tsum_split_at", "two_mul_floor_le"],
       "Analysis.Section_11_8": ["lims_of_continuousOn"],
       "Archive.Imo.Imo2024Q3": ["nth_le_N'aux_of_small_of_le"],
       "Archive.Imo.Imo2024Q5": ["reflect_row1_eq_zero", "firstMonster_eq_none_or"],
       "Compfiles.Imo2023P2": ["not_collinear_of_mem_sphere", "ne_of_mem_sphere_of_dist_ne"],
       "Compfiles.Usa2020P2": ["card_filter_ne"]}
A2 = False


def checks(mod, items):
    """items: (key, text) appended to the end of the working copy; returns the keys that compile."""
    wp = os.path.join(ROOT, work.rel(mod))
    src = open(wp, "rb").read()
    tmp = wp[:-5] + ".a1bar.lean"
    open(tmp, "wb").write(src)
    edits = [dict(start=len(src), end=len(src), text=t.encode(), key=k) for k, t in items]
    kept = batch.apply_batch(mod, tmp, edits) if edits else []
    if os.path.exists(tmp):
        os.remove(tmp)
    return {e["key"] for e in kept}


def opens_at(src, line):
    """A2: the `open` lines in scope at `line` (outside `open … in`), so that the gold header
    elaborates as in the file (`Ioo` of `open BoundedInterval`)."""
    stack = [[]]
    for l in src.splitlines()[:max(0, line - 1)]:
        if re.match(r"(namespace|section)\b", l):
            stack.append([])
        elif re.match(r"end\b", l) and len(stack) > 1:
            stack.pop()
        elif re.match(r"open\s", l) and not re.search(r"\sin\s*$", l):
            stack[-1].append(l.strip())
    return [o for s in stack for o in s]


def wrap(body, ns, opens=()):
    if opens:
        body = "\n" + "\n".join(opens) + "\n" + body
    for n in reversed(ns):
        body = f"\nnamespace {n}\n{body}\nend {n}\n"
    return body


def gold_header(mod, g):
    """The gold lemma's header; C1 may have declared it with a prefix (`MonsterData.g`)."""
    h = e1bar.gold_header(mod, g)
    if h or not A2:
        return h
    p = f"scripts/c1/edits/{mod}.patch"
    if os.path.exists(p):
        m = re.search(r"^\+\s*(?:private\s+)?(?:theorem|lemma)\s+([\w.']+\." + re.escape(g) + r")(?![\w'])",
                      open(p, encoding="utf-8").read(), re.M)
        if m:
            return e1bar.gold_header(mod, m.group(1))
    return None


def gold(mod, names):
    # A2: the checks go at the end of the file, where the section variables the gold header uses
    # (`N` in `(m : MonsterData N)`) are out of scope; they are bound automatically instead
    AI = "set_option autoImplicit true in\n" if A2 else ""
    golds = sorted(e1bar.gold_lemmas().get(mod, {}))
    if A2:
        golds = [g for g in golds if g in DEV.get(mod, [])]
    if not golds:
        return {}
    orig = open(work.orig_path(mod), encoding="utf-8").read()
    items = []
    for g in golds:
        h = gold_header(mod, g)
        if not h:
            continue
        hdr, line = h
        ns = e1bar.namespaces_at(orig, line)
        ops = opens_at(orig, line) if A2 else []
        W = lambda body: wrap(body, ns, ops)
        for tac in ("grind", "simp"):
            if names:
                items.append(((g, tac, True), W(f"\n{AI}theorem a1_gold_{g}_{tac} {hdr} := by {tac} [{', '.join(names)}]\n")))
            items.append(((g, tac, False), W(f"\n{AI}theorem a1_gold0_{g}_{tac} {hdr} := by {tac}\n")))
        # a lemma whose premises are in another form than the gold lemma's (piece 3): applied,
        # with its premises left to a call
        # the gold header must elaborate where it is checked, or the merge can never count
        items.append(((g, "header"), W(f"\n{AI}theorem a1_gold_{g}_header {hdr} := by sorry\n")))
        for i, n in enumerate(names):
            items.append(((g, "apply", True, n), W(f"\n{AI}theorem a1_gold_{g}_apply{i} {hdr} := by\n  apply {n} <;> first | grind | simp_all\n")))
    ok = checks(mod, items)
    for g in golds:
        if (g, "header") not in ok:
            print(f"{mod}: the gold header of {g} does not elaborate at the end of the file")
    if not names:
        return {g: False for g in golds}
    return {g: any((g, t, True) in ok and (g, t, False) not in ok for t in ("grind", "simp")) or
               (any(k[:3] == (g, "apply", True) for k in ok) and not any((g, t, False) in ok for t in ("grind", "simp")))
            for g in golds}


def criterion2(names):
    stmts = {
        "sigma_two_pow": "theorem a1_c2_{i} (k : ℕ) : σ 1 (2 ^ k) = mersenne (k + 1) := by {p}",
        "sigma_two_pow_mul": "theorem a1_c2_{i} (k y : ℕ) (h : Nat.Coprime (2 ^ k) y) : "
                             "σ 1 (2 ^ k * y) = mersenne (k + 1) * σ 1 y := by {p}",
    }
    items, i = [], 0
    for key, st in stmts.items():
        proofs = [f"simpa [mersenne] using {n} k" for n in names] + \
                 [f"simpa [mersenne] using {n} k y h" for n in names] + \
                 [f"grind [{', '.join(names + ['mersenne'])}]"] if names else []
        for p in proofs:
            items.append(((key, p), "\n" + st.format(i=i, p=p) + "\n"))
            i += 1
    ok = checks(EE, items)
    return {k: sorted(p for kk, p in ok if kk == k) for k in stmts}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mods", nargs="*")
    ap.add_argument("--all", action="store_true", help="batch 3 too (piece 5)")
    ap.add_argument("--a2", action="store_true", help="A2: data/a2, the development set")
    ap.add_argument("--json")
    a = ap.parse_args()
    global A2
    A2 = a.a2
    data = "data/a2" if A2 else "data/a1"
    rows, total = [], dict(lemmas=0, once=0, gold=0, goldHit=0)
    cross = []
    if not A2 and os.path.exists("data/a1/cross-lemmas.json"):
        cross = [x for x in json.load(open("data/a1/cross-lemmas.json"))["lemmas"] if x["result"].startswith("kept")]
    byBatch = {}
    for mod in a.mods or (list(DEV) if A2 else BATCH1 + BATCH2 + (BATCH3 if a.all else [])):
        p = f"{data}/lemmas/{mod}.json"
        if not os.path.exists(p):
            print(f"{mod}: no results")
            continue
        d = json.load(open(p))
        kept = [x for x in d["lemmas"] if x["result"].startswith("kept")]
        names = [x["lemma"] for x in kept]
        # piece 4: the lemmas across files this file uses, and the gate after them
        xs = [x["lemma"] for x in cross if any(u[0] == mod for u in x["uses"])]
        cp = f"data/a1/cross/{mod}.json"
        if xs and os.path.exists(cp):
            c = json.load(open(cp))
            d = dict(d, elabErrors=c["elabErrors"], statementsChanged=c["statementsChanged"],
                     leftHForm=c["leftHForm"], hformAfter=c["hformAfter"], tacticTheorems=c["tacticTheorems"])
        g = gold(mod, names + xs)
        r = dict(module=mod, gate=(d["elabErrors"] == 0 and not d["statementsChanged"] and not d["leftHForm"]),
                 elabErrors=d["elabErrors"], statementsChanged=d["statementsChanged"], leftHForm=d["leftHForm"],
                 hform=[d["hformBefore"], d["hformAfter"]], tacticTheorems=d["tacticTheorems"],
                 tried=d["lemmasTried"], kept=len(kept),
                 lemmas=[dict(name=x["lemma"], statement=x["statement"], proof=x["proof"], route=x["route"],
                              uses=x.get("finalUses"), usedBy=x.get("usedBy"), forms=x["forms"]) for x in kept],
                 once=sum(1 for x in kept if (x.get("finalUses") or 0) <= 1),
                 gold=len(g), goldHit=sorted(k for k, v in g.items() if v), goldMissed=sorted(k for k, v in g.items() if not v))
        if mod == EE:
            r["criterion2"] = criterion2(names)
        rows.append(r)
        total["lemmas"] += r["kept"]
        total["once"] += r["once"]
        total["gold"] += r["gold"]
        total["goldHit"] += len(r["goldHit"])
        b = byBatch.setdefault("batch 1" if mod in BATCH1 else "batch 2" if mod in BATCH2 else "batch 3" if mod in BATCH3 else "other",
                               dict(lemmas=0, once=0, gold=0, goldHit=0, routes={}))
        b["lemmas"] += r["kept"]
        b["once"] += r["once"]
        b["gold"] += r["gold"]
        b["goldHit"] += len(r["goldHit"])
        for x in r["lemmas"]:
            b["routes"][x["route"]] = b["routes"].get(x["route"], 0) + 1
        print(f"{mod}: gate {'ok' if r['gate'] else 'FAILED'}, H-form {r['hform'][0]} → {r['hform'][1]}, "
              f"lemmas {r['kept']} of {r['tried']} ({r['once']} used once), gold {len(r['goldHit'])} of {r['gold']}"
              + (f", criterion 2: {r['criterion2']}" if "criterion2" in r else ""), flush=True)
    if cross:
        total["lemmas"] += len(cross)
        byBatch["across files"] = dict(lemmas=len(cross), once=sum(1 for x in cross if len(x["uses"]) <= 1),
                                       routes={})
        for x in cross:
            byBatch["across files"]["routes"][x["route"]] = byBatch["across files"]["routes"].get(x["route"], 0) + 1
            print(f"across files: {x['lemma']} ({x['route']}), used by "
                  + ", ".join(f"{u[0].split('.')[-1]}.{u[1]}" for u in x["uses"]))
    for k, v in byBatch.items():
        print(k, json.dumps(v))
    print(json.dumps(total))
    if a.json:
        json.dump(dict(rows=rows, total=total, byBatch=byBatch, cross=cross), open(a.json, "w"), indent=1, ensure_ascii=False)


if __name__ == "__main__":
    main()
