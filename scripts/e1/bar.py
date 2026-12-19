#!/usr/bin/env python3
"""E1 Stage B, piece 4: measure the full run against SPEC §8's bar.

Reads the final working copies (.lake/e1/src) and the per-piece JSON (data/e1/{hoist,collapse,lemmas}),
and reports, per file and in total:

* the gate: elaboration errors and changed statements (must be none);
* H-form: tactic theorems in H-form, before (Stage A census) and after;
* extracted lemmas: kept, uses, single-use share, proof route;
* the σ lemmas of criterion (2) on Euclid–Euler;
* gold-set recall: a C1 gold lemma counts when an extracted lemma of its file proves it in one
  call (`grind [e1_…]` / `simp [e1_…]`, tested by compiling the statement at the end of the
  rewritten file, inside the namespaces open where C1 put it), a lower bound;
* reported only: lines and characters before and after, steps and characters per step, lemmas
  per one-call step (the "edges" of each node), steps that needed a cut, obtains left inside a
  step's proof.

usage: bar.py [--md FILE] [--json FILE] [--no-gold]
"""
import argparse, collections, glob, json, os, re, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, HERE)
import work  # noqa: E402
import batch  # noqa: E402

ROOT = ".lake/e1/src"
CAL = "CaseStudies.EuclidEuler.Original"
EXCLUDED = {"Analysis.MeasureTheory.Section_1_2_1"}
CALL = re.compile(r":=\s*by\s+(grind|simp|simp only|simpa|simp_all|omega|norm_num|linarith|nlinarith|positivity|ring|rw|rwa|aesop|exact)\b(.*)$")


MODS = None


def modules():
    if MODS:
        return MODS
    rows = [l.split() for l in open("scripts/c1/files.txt") if l.strip() and not l.startswith("#")]
    ms = [m for _, m, *_ in rows if m not in EXCLUDED]
    return ms + ([CAL] if CAL not in ms else [])


def load(path):
    return json.load(open(path)) if os.path.exists(path) else None


def step_stats(text):
    """One-line steps `have … := by CALL [L]`: count of lemma names per call; steps; obtains nested."""
    per, steps, nested_obtain = [], 0, 0
    for l in text.splitlines():
        s = l.lstrip(" ")
        ind = len(l) - len(s)
        if re.match(r"(have|obtain)\b", s):
            steps += 1
        if s.startswith("obtain") and ind >= 4:
            nested_obtain += 1
        m = CALL.search(l) if s.startswith("have") else None
        if m:
            lst = re.search(r"\[([^\]]*)\]", m.group(2))
            per.append(len([x for x in lst.group(1).split(",") if x.strip()]) if lst else 0)
    return per, steps, nested_obtain


def gold_lemmas():
    out = collections.defaultdict(dict)
    for f in glob.glob("data/c1/*.json"):
        d = json.load(open(f))
        for g in d["groups"]:
            if g.get("status") == "kept" and g.get("verdict") in ("mathematics", "proof technique"):
                out[d["module"]].setdefault(g["lemma"], []).append(g.get("members") or [])
    return out


def gold_header(mod, name):
    """The C1 gold lemma's header (`(binders) : type`) and the namespaces open where C1 put it."""
    p = f"scripts/c1/edits/{mod}.patch"
    if not os.path.exists(p):
        return None
    lines = open(p, encoding="utf-8").read().splitlines()
    hunk_line = None
    for i, l in enumerate(lines):
        m = re.match(r"@@ -(\d+)", l)
        if m:
            hunk_line, off = int(m.group(1)), 0
            continue
        if hunk_line is None:
            continue
        if l.startswith("+") and re.match(r"\+\s*(private\s+)?(theorem|lemma)\s+" + re.escape(name) + r"\b", l):
            hdr = l[1:]
            j = i + 1
            while ":=" not in hdr and j < len(lines) and lines[j].startswith("+"):
                hdr += " " + lines[j][1:].strip()
                j += 1
            hdr = hdr.split(":=")[0]
            hdr = re.sub(r"^\s*(private\s+)?(theorem|lemma)\s+" + re.escape(name), "", hdr).strip()
            return hdr, hunk_line + off
        if not l.startswith("+"):
            off += 1
    return None


def namespaces_at(src, line):
    ns = []
    for l in src.splitlines()[:max(0, line - 1)]:
        m = re.match(r"\s*namespace\s+(\S+)", l)
        if m:
            ns.append(("n", m.group(1)))
        elif re.match(r"\s*section\b", l):
            ns.append(("s", ""))
        elif re.match(r"\s*end\b", l) and ns:
            ns.pop()
    return [x for k, x in ns if k == "n"]


def gold_check(mod, lemmas, golds, orig_src):
    """For each gold lemma: does `grind [e1…]`/`simp [e1…]` prove it in the rewritten file?"""
    wp = os.path.join(ROOT, work.rel(mod))
    if not lemmas or not golds or not os.path.exists(wp):
        return {g: False for g in golds}
    src = open(wp, "rb").read()
    names = ", ".join(lemmas)
    edits, res = [], {}
    for g in golds:
        h = gold_header(mod, g)
        if not h:
            res[g] = False
            continue
        hdr, line = h
        ns = namespaces_at(orig_src, line)
        for tac in ("grind", "simp"):
            body = f"\ntheorem e1_gold_{g}_{tac} {hdr} := by {tac} [{names}]\n"
            for n in ns:
                body = f"\nnamespace {n}\n{body}\nend {n}\n"
            edits.append(dict(start=len(src), end=len(src), text=body.encode(), g=g))
    keep = open(wp, "rb").read()
    tmpwp = wp[:-5] + ".e1gold.lean"
    open(tmpwp, "wb").write(src)
    # each check is a separate edit at the end of the file; zero-width edits at one place are
    # applied together, and failing ones are dropped by the error lines they produce
    kept = batch.apply_batch(mod, tmpwp, [dict(e, start=len(src) + i * 0) for i, e in enumerate(edits)])
    os.remove(tmpwp) if os.path.exists(tmpwp) else None
    assert open(wp, "rb").read() == keep
    for e in kept:
        res[e["g"]] = True
    for g in golds:
        res.setdefault(g, False)
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--md")
    ap.add_argument("--json")
    ap.add_argument("--no-gold", action="store_true")
    ap.add_argument("--modules", help="file with one module per line (default: all 23 + Euclid–Euler)")
    a = ap.parse_args()
    global MODS
    if a.modules:
        MODS = [l.strip() for l in open(a.modules) if l.strip()]
    gl = gold_lemmas()
    rows, tot = [], collections.Counter()
    hist = collections.Counter()
    all_lemmas = []
    for m in modules():
        L = load(f"data/e1/lemmas/{m}.json")
        C = load(f"data/e1/collapse/{m}.json")
        S = load(f"data/e1/{m}.json")  # Stage A census (original file)
        wp = os.path.join(ROOT, work.rel(m))
        if L is None or not os.path.exists(wp):
            rows.append(dict(module=m, done=False))
            continue
        orig = open(work.orig_path(m), encoding="utf-8").read()
        new = open(wp, encoding="utf-8").read()
        per, steps, nob = step_stats(new)
        _, steps0, nob0 = step_stats(orig)
        for k in per:
            hist[min(k, 6)] += 1
        # kept = still declared in the final copy; uses counted in the final copy (a later
        # pass can inline or rewrite a use)
        # every `lemma e1_N` in the final copy, from any pass (shared lemmas, intro/obtain lifts);
        # uses counted in the final copy
        info = {x["lemma"]: x for x in L["lemmas"] if x["result"].startswith("kept")}
        lifted = {x["lemma"]: x for x in (load(f"data/e1/lift/{m}.json") or []) if x.get("result") == "lemma"}
        kept = []
        for nm in re.findall(r"\blemma (e1_\d+)\b", new):
            base = info.get(nm) or dict(lemma=nm, statement=(lifted.get(nm) or {}).get("type", ""),
                                        route="lift" if nm in lifted else "?", call="", result="kept")
            kept.append(dict(base, uses=len(re.findall(rf"\b{nm}\b", new)) - 1))
        for x in kept:
            all_lemmas.append(dict(module=m, **x))
        cuts = sum(1 for e in (C or {}).get("edits", []) if e["kind"].startswith("cut") and e["result"] == "kept")
        r = dict(module=m, done=True, elabErrors=L["elabErrors"], changed=len(L["statementsChanged"]),
                 tactic=L["tacticTheorems"], hform0=S["hform"] if S else None, hform=L["hformAfter"],
                 nested=L["nestedAfter"], lemmas=len(kept), uses=sum(x["uses"] for x in kept),
                 lines0=orig.count("\n"), lines=new.count("\n"), chars0=len(orig), chars=len(new),
                 steps0=steps0, steps=steps, cuts=cuts, obtainsNested0=nob0, obtainsNested=nob,
                 inlined=len(L.get("inlined", [])))
        golds = sorted(gl.get(m, {}))
        if golds:
            r["gold"] = len(golds)
            r["goldHit"] = 0 if a.no_gold else sum(gold_check(m, [x["lemma"] for x in kept], golds, orig).values())
        rows.append(r)
        for k in ("tactic", "hform", "lemmas", "uses", "lines0", "lines", "chars0", "chars", "steps0", "steps",
                  "cuts", "obtainsNested0", "obtainsNested", "inlined", "gold", "goldHit", "nested"):
            if m != CAL and isinstance(r.get(k), int):
                tot[k] += r[k]
        if m != CAL and r.get("hform0") is not None:
            tot["hform0"] += r["hform0"]
        tot["gateFail"] += (r["elabErrors"] or 0) > 0 or r["changed"] > 0
    single = sum(1 for x in all_lemmas if x["uses"] < 2)
    res = dict(rows=rows, totals=dict(tot), lemmas=all_lemmas, callLemmaHistogram=dict(hist),
               singleUseShare=(single / len(all_lemmas)) if all_lemmas else None)
    if a.json:
        json.dump(res, open(a.json, "w"), indent=1, ensure_ascii=False)
    md = []
    md.append(f"| module | H-form before | H-form after | lemmas | uses | lines | steps | cuts | obtains in steps | gold |")
    md.append("|---|---|---|---|---|---|---|---|---|---|")
    for r in rows:
        if not r["done"]:
            md.append(f"| {r['module']} | (not done) |||||||||")
            continue
        md.append(f"| {r['module']} | {r['hform0']}/{r['tactic']} | {r['hform']}/{r['tactic']} | {r['lemmas']} | {r['uses']} | "
                  f"{r['lines0']} → {r['lines']} | {r['steps0']} → {r['steps']} | {r['cuts']} | {r['obtainsNested0']} → {r['obtainsNested']} | "
                  f"{str(r.get('goldHit', '')) + '/' + str(r['gold']) if 'gold' in r else ''} |")
    out = "\n".join(md)
    if a.md:
        open(a.md, "w").write(out + "\n")
    print(out)
    print(json.dumps(res["totals"]), "single-use share:", res["singleUseShare"], "histogram:", dict(sorted(hist.items())))


if __name__ == "__main__":
    main()
