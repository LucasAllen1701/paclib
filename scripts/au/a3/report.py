#!/usr/bin/env python3
"""A3: the report of a run of scripts/au/same.py (docs/A1.md §12).

What this version promises is narrow: every group of statements that are the same up to renaming
(as `paclib same` finds them) is factored into one lemma, and the file still passes the gate. So
the report counts, per file and in total:

* the gate: the file compiles, no statement changed, no theorem left H-form;
* coverage: of the groups found, how many were factored (a lemma with at least two calls, or an
  existing theorem with at least one), and for each group that was not, why;
* the lemmas: new lemmas, existing theorems now called, and the calls.

With --gold (held-out only) it also scores the run against the 23 gold merges of A2 piece 3 with
scripts/au/heldout/score.py, as a reference: most gold merges need a constant turned into a
variable, which this version does not do, so a low number there is expected. The number that fits
this version is the gold merges found by the first clause, "a kept lemma has the gold statement
up to renaming".

  report.py [--heldout] [--gold] [--json FILE] [MODULE…]
"""
import argparse, collections, json, os, sys

HERE = os.path.dirname(__file__)
sys.path[:0] = [os.path.join(HERE, "..", "heldout"), os.path.join(HERE, "..", "..", "c1"), os.path.join(HERE, "..", "..", "e1")]


def why(x):
    r = x["result"]
    if r.startswith("kept"):
        return None
    if r.startswith("already factored"):
        return "already factored (an alias)"
    if r.startswith("too few members"):
        ws = {n["why"] for n in x["notes"] if n["why"]}
        if any("not found" in w for w in ws):
            return "a step not found in the source text"
        if any("overlaps" in w for w in ws):
            return "overlaps another group's call"
        if any("before or inside" in w for w in ws):
            return "the only other member comes before the theorem"
        return "too few members can be rewritten"
    if r.startswith("no proof text"):
        return "no proof text found (steps not written as `have`)"
    if r.startswith("statement does not print"):
        return "the statement does not print back to source"
    if r.startswith("lemma does not compile"):
        return "the lemma does not compile with any member's proof"
    if r.startswith("reverted"):
        return "the calls do not compile"
    return r


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mods", nargs="*")
    ap.add_argument("--heldout", action="store_true")
    ap.add_argument("--gold", action="store_true")
    ap.add_argument("--json")
    a = ap.parse_args()
    d = "data/a3/heldout/lemmas" if a.heldout else "data/a3/lemmas"
    mods = a.mods or sorted(f[:-5] for f in os.listdir(d) if f.endswith(".json"))
    tot = collections.Counter()
    reasons = collections.Counter()
    rows = []
    if a.gold:
        import score
    for mod in mods:
        r = json.load(open(f"{d}/{mod}.json"))
        kept = [x for x in r["lemmas"] if x["result"].startswith("kept")]
        gate = r["elabErrors"] == 0 and not r["statementsChanged"] and not r["leftHForm"]
        rs = collections.Counter(why(x) for x in r["lemmas"] if why(x))
        row = dict(module=mod, gate=gate, theorems=r["statements"]["theorem"], steps=r["statements"]["step"],
                   groups=r["groups"], members=r["members"], factored=len(kept),
                   new=r["lemmasNew"], reused=r["lemmasReused"], calls=r["calls"],
                   notFactored=dict(rs))
        if a.gold and score.golds(mod):
            names = [x["full"] if x["new"] or "." not in x["full"] else "_root_." + x["full"] for x in kept]
            g = score.score(mod, ".lake/e1/src", names)
            row["gold"] = len(g)
            row["goldFound"] = sum(v["found"] for v in g.values())
            row["goldSame"] = sum(any(b.startswith("the same statement") for b in v["by"]) for v in g.values())
            row["goldDetail"] = {k: v["by"] for k, v in g.items()}
        rows.append(row)
        for k in ("theorems", "steps", "groups", "members", "factored", "new", "reused", "calls", "gold", "goldFound", "goldSame"):
            tot[k] += row.get(k, 0)
        tot["gate"] += gate
        tot["files"] += 1
        reasons.update(rs)
        print(f"{mod}: gate {'ok' if gate else 'FAILED'}, {row['groups']} groups ({row['members']} members), "
              f"{row['factored']} factored: {row['new']} new lemmas, {row['reused']} existing theorems, {row['calls']} calls"
              + (f"; gold {row['goldFound']} of {row['gold']} ({row['goldSame']} the same statement)" if "gold" in row else "")
              + "".join(f"\n    not factored: {k}: {v}" for k, v in rs.items()))
    print(json.dumps(dict(total=tot, notFactored=reasons)))
    if a.json:
        os.makedirs(os.path.dirname(a.json), exist_ok=True)
        json.dump(dict(total=tot, notFactored=reasons, files=rows), open(a.json, "w"), indent=1, ensure_ascii=False)


if __name__ == "__main__":
    main()
