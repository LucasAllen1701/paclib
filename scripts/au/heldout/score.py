#!/usr/bin/env python3
"""A2 piece 3: the held-out run against the bar (docs/A1.md §6, step 4).

Reads data/a2/heldout/lemmas/MODULE.json and the rewritten working copies (.lake/e1/src), and the
23 gold merges of scripts/au/heldout/gold/MODULE.json, and reports per file and in total:

* the gate: elaboration errors, changed statements, theorems that left H-form (must be none);
* lemmas kept, and the share used only once (criterion 5);
* held-out recall (criterion 3), as fixed in docs/A1.md §6 step 4: a gold merge is found when a
  kept lemma has its statement up to renaming (`apply L <;> assumption` proves it), or when a call
  with the kept lemmas (`grind [L…]`, `simp [L…]`, or `apply L <;> first | grind | simp_all`, also
  with `assumption` first) proves its statement and the same calls without them (`grind`,
  `simp`) do not.

Each gold statement is checked in the rewritten file just after the last declaration that is an
instance of it, so that it sees the section variables, namespaces and `open`s its instances see,
and every kept lemma placed before one of its instances.

  score.py [MODULE…] [--json FILE]       the run's result
  score.py --gold [MODULE…]              the check of the scorer: the gold files themselves
                                         (.lake/heldout/gold), with the gold lemmas as the kept
                                         lemmas, must find every gold merge
"""
import argparse, json, os, re, sys

HERE = os.path.dirname(__file__)
sys.path[:0] = [os.path.join(HERE, "..", "..", "c1"), os.path.join(HERE, "..", "..", "e1")]
import work  # noqa: E402
import batch  # noqa: E402

GOLD = "scripts/au/heldout/gold"
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|instance|example)\s+([^\s:({\[]+)", re.M)


def modules():
    return sorted(f[:-5] for f in os.listdir(GOLD) if f.endswith(".json"))


def golds(mod):
    d = json.load(open(os.path.join(GOLD, mod + ".json")))
    out = {}
    for g in d["groups"]:
        if g["verdict"] != "merge":
            continue
        x = out.setdefault(g["lemma"], dict(lemma=g["lemma"], statement=g["statement"], instances=[]))
        x["instances"] += [i for i in g["instances"] if i not in x["instances"]]
    return list(out.values())


def header(stmt):
    """The binders and type of a gold statement (`lemma NAME binders : type`)."""
    s = re.sub(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\s+\S+\s*", "", stmt.strip(), count=1)
    return re.sub(r"\s*:=\s*(by)?\s*$", "", s)


def decl_end(src, name):
    """Byte offset just after the declaration whose short name ends `name`, or None."""
    short = name.split(".")[-1]
    best = None
    for m in DECL.finditer(src):
        n = m.group(1)
        if n == short or n.endswith("." + short):
            best = m
    if best is None:
        return None
    # the declaration ends before the next line that starts at column 0 (other than a blank line)
    i = src.find("\n", best.end())
    while i != -1 and i + 1 < len(src):
        nxt = src[i + 1]
        if nxt not in " \t\n":
            return i + 1
        i = src.find("\n", i + 1)
    return len(src)


def check(mod, root, items):
    """items: (key, offset, text) inserted into the file of `root`; the keys that compile."""
    wp = os.path.join(root, work.rel(mod))
    src = open(wp, "rb").read()
    tmp = wp[:-5] + ".a2score.lean"
    open(tmp, "wb").write(src)
    edits = [dict(start=o, end=o, text=t.encode(), key=k) for k, o, t in sorted(items, key=lambda x: x[1])]
    try:
        kept = batch.apply_batch(mod, tmp, edits) if edits else []
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)
    return {e["key"] for e in kept}


def score(mod, root, names):
    src = open(os.path.join(root, work.rel(mod)), encoding="utf-8").read()
    gs = golds(mod)
    items, where = [], {}
    for i, g in enumerate(gs):
        ends = [decl_end(src, n) for n in g["instances"]]
        ends = [e for e in ends if e is not None]
        if not ends:
            where[g["lemma"]] = None
            continue
        at = len(src[:max(ends)].encode())
        where[g["lemma"]] = at
        hdr = header(g["statement"])
        k = g["lemma"]
        thm = lambda tag, proof: f"\ntheorem a2_gold_{i}_{tag} {hdr} := by\n  {proof}\n\n"
        items.append(((k, "header"), at, thm("header", "sorry")))
        for tac in ("grind", "simp"):
            items.append(((k, tac, False), at, thm(tac + "0", tac)))
            if names:
                items.append(((k, tac, True), at, thm(tac, f"{tac} [{', '.join(names)}]")))
        for j, n in enumerate(names):
            items.append(((k, "apply", n), at, thm(f"apply{j}", f"apply {n} <;> first | grind | simp_all")))
            # the gold statement up to renaming: the lemma applied, each premise a hypothesis
            items.append(((k, "apply", n + " <;> first | assumption | …"), at, thm(f"apply{j}a", f"apply {n} <;> first | assumption | grind | simp_all")))
            # the bar's first clause, a kept lemma with the gold statement up to renaming, which
            # counts even where `grind` or `simp` alone proves the statement
            items.append(((k, "same", n), at, thm(f"same{j}", f"apply {n} <;> assumption")))
    ok = check(mod, root, items)
    res = {}
    for g in gs:
        k = g["lemma"]
        alone = any((k, t, False) in ok for t in ("grind", "simp"))
        by = [f"{t} [kept]" for t in ("grind", "simp") if (k, t, True) in ok] + \
             [f"apply {x[2]}" for x in ok if x[:2] == (k, "apply")]
        same = [f"the same statement: {x[2]}" for x in ok if x[:2] == (k, "same")]
        res[k] = dict(found=bool(same) or (bool(by) and not alone), by=sorted(same + by), provedAlone=alone,
                      headerOk=(k, "header") in ok, placed=where[k] is not None)
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mods", nargs="*")
    ap.add_argument("--gold", action="store_true")
    ap.add_argument("--json")
    a = ap.parse_args()
    mods = a.mods or modules()
    rows, tot = [], dict(gold=0, found=0, lemmas=0, once=0, gate=0, files=0)
    for mod in mods:
        if a.gold:
            names = [g["lemma"] for g in golds(mod)]
            r = dict(module=mod, gold=score(mod, ".lake/heldout/gold", names))
        else:
            p = f"data/a2/heldout/lemmas/{mod}.json"
            if not os.path.exists(p):
                print(f"{mod}: no results")
                continue
            d = json.load(open(p))
            kept = [x for x in d["lemmas"] if x["result"].startswith("kept")]
            names = [x["lemma"] for x in kept]
            gate = d["elabErrors"] == 0 and not d["statementsChanged"] and not d["leftHForm"]
            once = sum(1 for x in kept if (x.get("finalUses") or 0) <= 1)
            r = dict(module=mod, gate=gate, elabErrors=d["elabErrors"], statementsChanged=d["statementsChanged"],
                     leftHForm=d["leftHForm"], hform=[d["hformBefore"], d["hformAfter"]],
                     tried=d["lemmasTried"], kept=len(kept), once=once,
                     lemmas=[dict(name=x["lemma"], statement=x["statement"], proof=x["proof"], route=x["route"],
                                  uses=x.get("finalUses"), usedBy=x.get("usedBy")) for x in kept],
                     gold=score(mod, ".lake/e1/src", names) if golds(mod) else {})
            tot["lemmas"] += len(kept)
            tot["once"] += once
            tot["gate"] += gate
        tot["files"] += 1
        g = r["gold"]
        tot["gold"] += len(g)
        tot["found"] += sum(v["found"] for v in g.values())
        rows.append(r)
        bad = [k for k, v in g.items() if not v["headerOk"] or not v["placed"]]
        extra = "" if a.gold else f"gate {'ok' if r['gate'] else 'FAILED'}, lemmas {r['kept']} ({r['once']} used once), "
        print(f"{mod}: {extra}gold {sum(v['found'] for v in g.values())} of {len(g)}"
              + (f"  [not checkable: {bad}]" if bad else "")
              + "".join(f"\n    {k}: {'found by ' + ', '.join(v['by']) if v['found'] else 'missed' + (' (proved without the lemmas)' if v['provedAlone'] else '')}"
                        for k, v in g.items()))
    print(json.dumps(tot))
    if a.json:
        os.makedirs(os.path.dirname(a.json), exist_ok=True)
        json.dump(dict(total=tot, files=rows), open(a.json, "w"), indent=1, ensure_ascii=False)


if __name__ == "__main__":
    main()
