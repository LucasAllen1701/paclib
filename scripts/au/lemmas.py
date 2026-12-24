#!/usr/bin/env python3
"""A1 pieces 2 and 3: from candidate to lemma in the file (SPEC §8, A1).

Reads the antiunifier's report (`paclib au`, data/a1/MODULE.json) on the H-formalizer's output
(the working copy .lake/e1/src/PATH.lean; its first state is saved to .lake/a1/in/PATH.lean and
every run starts from there). For each candidate that is proved (by one call, or by route (c)),
prints back, is not shallow and is non-trivial (its instances use at least two lemma constants):

* candidates with the same statement are one lemma, with the instances of all of them;
* lemmas are ranked as SPEC A1 decision 4 says: most instances, then fewer premises, then the
  shorter statement;
* each lemma goes before the first declaration that has an instance:
  `theorem NAME : STATEMENT := by intros; CALL`, or, for route (c) (piece 3), the first
  instance's own proof replayed on the general statement (`body` in the report);
* each instance is rewritten to use it (decision 5): a step becomes `have s : T := L a₁ … aₙ`,
  a theorem `exact L a₁ … aₙ`, a calc line `_ = rhs := L a₁ … aₙ` (a core: `by rw [L a₁ …]`),
  a run of calc lines one line; `by grind [L]` and `by simp [L]` are the fallbacks;
* an instance edit is kept only if the file compiles with it (`batch.apply_batch`), and a lemma
  only if at least two instances use it.

Finally the statements are compared with the original file's (C1's check) and the H-form census
is taken again: no theorem may leave H-form.

usage: lemmas.py MODULE [--report FILE]
Writes data/a1/lemmas/MODULE.json and scripts/au/edits/MODULE.patch.

A2 (`PACLIB_A2=1`, merge only): before each round the flagger's groups are computed on the working
copy (scripts/au/groups.py) and the antiunifier pairs only units in a common group; outputs go to
data/a2/ and scripts/au/a2/edits/ instead.
"""
import argparse, difflib, json, os, re, shutil, subprocess, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, os.path.join(HERE, "..", "e1"))
import work  # noqa: E402
import hoist  # noqa: E402
import batch  # noqa: E402

ROOT = hoist.ROOT
IN = ".lake/a1/in"
# A2 (PACLIB_A2=1): merge only within the flagged groups (scripts/au/groups.py, recomputed on the
# working copy before each round), with its own outputs
A2 = os.environ.get("PACLIB_A2") == "1"
OUT = "data/a2/lemmas" if A2 else "data/a1/lemmas"
DATA = "data/a2" if A2 else "data/a1"
EDITS = "scripts/au/a2/edits" if A2 else "scripts/au/edits"
# A2 piece 3 (PACLIB_A2_HELDOUT=1): the one run on the held-out files, from their H-form copies
# (docs/A1.md §6, step 2), with its own outputs
if A2 and os.environ.get("PACLIB_A2_HELDOUT") == "1":
    IN = ".lake/heldout/in"
    OUT, DATA, EDITS = "data/a2/heldout/lemmas", "data/a2/heldout", "scripts/au/a2/heldout/edits"
IDENT = hoist.IDENT


def line_offsets(src):
    offs = [0]
    for i, ch in enumerate(src):
        if ch == 10:
            offs.append(i + 1)
    return offs


def indent(line):
    return len(line) - len(line.lstrip(" "))


class File:
    def __init__(self, src):
        self.src = src
        self.offs = line_offsets(src)
        self.lines = src.decode().split("\n")

    def off(self, ln):
        """Byte offset of the start of line ln (0-based)."""
        return self.offs[min(ln, len(self.offs) - 1)]

    def line_end(self, ln):
        return self.off(ln + 1)

    def extent(self, ln, ind, stop):
        """Lines ln.. until the next non-blank line indented at most ind, before stop."""
        j = ln + 1
        while j < stop and (not self.lines[j].strip() or indent(self.lines[j]) > ind):
            j += 1
        # trailing blank lines stay outside
        while j - 1 > ln and not self.lines[j - 1].strip():
            j -= 1
        return j

    def byte_col(self, ln, col_chars):
        return self.off(ln) + len(self.lines[ln][:col_chars].encode())


def decl_lines(rep, f, decl):
    r = rep["decls"].get(decl)
    if not r:
        return None
    return r[0] - 1, min(r[1], len(f.lines))


def main_steps(f, a, b):
    """The main-chain `have`s of the declaration on lines [a, b): (line, name)."""
    hs = []
    for ln in range(a + 1, b):
        m = re.match(r"(\s*)have\s+(" + IDENT + r")", f.lines[ln])
        if m:
            hs.append((ln, m.group(2), len(m.group(1))))
    if not hs:
        return [], None
    ind = min(h[2] for h in hs)
    return [(ln, n) for ln, n, i in hs if i == ind], ind


def proof_start(f, ln, stop):
    """Line and column (chars) of the first `:=` from line ln on (the proof of a have/line)."""
    for j in range(ln, stop):
        k = f.lines[j].find(":=")
        if k >= 0:
            return j, k
    return None


def calc_lines(f, a, b):
    """The lines of the first `calc` block in lines [a, b): list of (start line, end line)."""
    for ln in range(a, b):
        k = re.search(r"\bcalc\b", f.lines[ln])
        if not k:
            continue
        rest = f.lines[ln][k.end():].strip()
        first = ln if rest else ln + 1
        while first < b and not f.lines[first].strip():
            first += 1
        # the following lines start with `_`
        us = [j for j in range(first + 1, b) if f.lines[j].lstrip().startswith("_ ")]
        if not us:
            return None
        ind = indent(f.lines[us[0]])
        us = [j for j in us if indent(f.lines[j]) == ind]
        starts = [first] + us
        out = []
        for i, s in enumerate(starts):
            e = starts[i + 1] if i + 1 < len(starts) else f.extent(s, ind, b)
            out.append((s, e))
        # the last line ends where the block does
        s, _ = out[-1]
        out[-1] = (s, f.extent(s, ind if s != first else indent(f.lines[s]), b))
        return out
    return None


def replace_proof(f, s, e, new):
    """Edit replacing the proof of the item on lines [s, e) (from its `:=`) by `new`."""
    p = proof_start(f, s, e)
    if not p:
        return None
    j, k = p
    return (f.byte_col(j, k), f.off(e), (new.rstrip("\n") + "\n").encode())


def alts(kind, app, name):
    """The proofs to try for an instance, best first."""
    if kind == "core":
        return [f":= by rw [{app}]", f":= by simp [{name}]", f":= by grind [{name}]"]
    return [f":= {app}", f":= by grind [{name}]", f":= by simp [{name}]"]


def instance_edits(rep, f, u, app, name):
    """Alternative edits (start, end, bytes) rewriting one instance to use the lemma."""
    dl = decl_lines(rep, f, u["decl"])
    if not dl:
        return [], "declaration not found"
    a, b = dl
    if u["kind"] == "theorem":
        for j in range(a, b):
            m = re.search(r":=\s*by\b|:=\s*$", f.lines[j])
            if m:
                st = f.byte_col(j, m.start())
                return [(st, f.off(b), f":= by\n  {t}\n".encode()) for t in
                        [f"exact {app}", f"apply {app}", f"grind [{name}]"]], ""
        return [], "proof not found"
    steps, ind = main_steps(f, a, b)
    if u["step"]:
        same = [ln for ln, n in steps if n == u["step"]]
        if u["stepOcc"] >= len(same):
            return [], f"step {u['step']} not found"
        s = same[u["stepOcc"]]
        e = f.extent(s, ind, b)
    else:
        s = steps[-1][0] if steps else a
        s = f.extent(s, ind, b) if steps else a + 1
        e = b
    if u["line"]:
        i, n = u["line"]
        cl = calc_lines(f, s, e)
        if not cl or len(cl) != n:
            return [], f"calc block of {n} lines not found"
        if u["kind"] == "chain":
            w = u["width"]
            ls, le = cl[i][0], cl[i + w - 1][1]
            last = " ".join(f.lines[k].strip() for k in range(cl[i + w - 1][0], cl[i + w - 1][1]))
            m = re.match(r"_\s*=\s*(.*?)\s*:=", last)
            if not m:
                return [], "chain line is not `_ = … :=`"
            col = indent(f.lines[ls])
            return [(f.off(ls), f.off(le), f"{' ' * col}_ = {m.group(1)} {t}\n".encode())
                    for t in [f":= {app}", f":= by grind [{name}]"]], ""
        ls, le = cl[i]
        out = [replace_proof(f, ls, le, t) for t in alts(u["kind"], app, name)]
        return [x for x in out if x], ""
    if u["kind"] == "step" or (u["kind"] == "core" and u["ofStep"]):
        if not u["step"]:
            return [], "no step"
        out = [replace_proof(f, s, e, t) for t in alts(u["kind"], app, name)]
        return [x for x in out if x], ""
    # a sub-term somewhere in a step: the step is proved with the lemma
    if u["step"]:
        out = [replace_proof(f, s, e, t) for t in [f":= by grind [{name}]", f":= by simp [{name}]"]]
        return [x for x in out if x], ""
    return [], "sub-term outside a step"


def decl_start_byte(f, ln):
    """Start of the declaration on line ln, its attributes and docstring included."""
    j = ln
    while j > 0 and f.lines[j - 1].startswith("@["):
        j -= 1
    if j > 0 and f.lines[j - 1].rstrip().endswith("-/"):
        k = j - 1
        while k >= 0 and "/--" not in f.lines[k] and not (k < j - 1 and "-/" in f.lines[k]):
            k -= 1
        if k >= 0 and "/--" in f.lines[k]:
            j = k
    return f.off(j)


def group(rep, tried=(), lemma_names=()):
    """Candidates worth inserting, merged by statement, ranked (decision 4). Statements tried in an
    earlier round, and instances inside a lemma found earlier, are left out."""
    out = {}
    for c in rep["candidates"]:
        if not (c.get("proof") and c.get("source") and not c["shallow"] and c["nontrivial"]):
            continue
        if c["source"] in tried:
            continue
        if any(c[u]["decl"].split(".")[-1] in lemma_names for u in ("u1", "u2")):
            continue
        g = out.setdefault(c["source"], dict(source=c["source"], name=c["name"], proof=c["proof"],
                                             premises=c["premises"], route=c["route"],
                                             lemmas=c["lemmas"], body=c.get("body", ""),
                                             options=c.get("options", []),
                                             insts=[], keys=set()))
        for u, app in zip((c["u1"], c["u2"]), c["apps"]):
            k = (u["decl"], u["kind"], u["step"], u["stepOcc"], tuple(u["line"] or ()), u["width"], u["ofStep"], u["type"])
            if k not in g["keys"]:
                g["keys"].add(k)
                g["insts"].append(dict(u=u, app=app))
    gs = list(out.values())
    gs.sort(key=lambda g: (-len(g["insts"]), g["premises"], len(g["source"])))
    return gs


def plan(rep, f, gs, taken_names):
    """Lemma texts and instance edits, best lemma first; an instance edit that overlaps one of a
    better lemma is left out."""
    plans, used = [], []
    for g in gs:
        name = g["name"]
        base, k = name, 2
        while name in taken_names or re.search(r"(?<![\w.'])" + re.escape(name) + r"(?![\w'])", f.src.decode()):
            name = f"{base}_{k}"
            k += 1
        taken_names.add(name)
        insts = []
        for it in g["insts"]:
            app = it["app"]
            if app.split(" ", 1)[0] != name:
                app = name + app[len(app.split(" ", 1)[0]):]
            es, why = instance_edits(rep, f, it["u"], app, name)
            if not es:
                insts.append(dict(it, why=why, cands=[]))
                continue
            span = (min(e[0] for e in es), max(e[1] for e in es))
            if any(a < span[1] and span[0] < b for a, b in used):
                insts.append(dict(it, why="overlaps a better lemma's instance", cands=[]))
                continue
            insts.append(dict(it, why="", cands=es, span=span))
        live = [i for i in insts if i["cands"]]
        if len(live) < 2:
            plans.append(dict(g=g, name=name, insts=insts, skip=True))
            continue
        for i in live:
            used.append(i["span"])
        first = min(decl_lines(rep, f, i["u"]["decl"])[0] for i in live)
        decls = sorted({i["u"]["decl"].split(".")[-1] for i in live})
        doc = f"/-- Found by the antiunifier ({'A2' if A2 else 'A1'}): used by {', '.join(decls)}. -/\n"
        # the instances' `set_option … in` prefixes (A2), which the replayed proof may need
        doc = "".join(o + "\n" for o in g.get("options", [])) + doc
        if g.get("body"):
            # route (c): the first instance's own proof, replayed on the general statement
            text = f"{doc}theorem {name} : {g['source']} := by{g['body']}\n".encode()
        else:
            call = g["proof"].split("; ", 1)[1] if g["proof"].startswith("intros; ") else g["proof"]
            text = f"{doc}theorem {name} : {g['source']} := by\n  intros\n  {call}\n\n".encode()
        plans.append(dict(g=g, name=name, insts=insts, skip=False, at=decl_start_byte(f, first), text=text,
                          choice={id(i): 0 for i in live}))
    return plans


def apply(mod, wp, src0, plans):
    """Apply the lemmas and their instance edits; retry failed instances with their fallbacks.
    Returns {(plan index, instance index or -1)} kept."""
    def edits():
        es = []
        for pi, p in enumerate(plans):
            if p["skip"]:
                continue
            es.append(dict(start=p["at"], end=p["at"], text=p["text"], tag=(pi, -1), rec=p.setdefault("rec", {})))
            for ii, it in enumerate(p["insts"]):
                c = p["choice"].get(id(it))
                if it["cands"] and c is not None and c < len(it["cands"]):
                    a, b, t = it["cands"][c]
                    es.append(dict(start=a, end=b, text=t, tag=(pi, ii), rec=it))
        return es

    tags = set()
    for rnd in range(3):
        open(wp, "wb").write(src0)
        es = edits()
        kept = batch.apply_batch(mod, wp, es)
        tags = {e["tag"] for e in kept}
        for e in es:
            if e["tag"] not in tags and e.get("error") and isinstance(e.get("rec"), dict):
                e["rec"].setdefault("errors", []).append(e["error"][:200])
        again = False
        for pi, p in enumerate(plans):
            if p["skip"]:
                continue
            for ii, it in enumerate(p["insts"]):
                c = p["choice"].get(id(it))
                if c is None or (pi, ii) in tags:
                    continue
                if (pi, -1) in tags and c + 1 < len(it["cands"]):
                    p["choice"][id(it)] = c + 1
                    again = True
                else:
                    p["choice"][id(it)] = None
        if not again:
            break
    # keep the lemmas used at least twice
    drop = False
    for pi, p in enumerate(plans):
        if p["skip"]:
            continue
        uses = sum((pi, ii) in tags for ii in range(len(p["insts"])))
        if (pi, -1) not in tags or uses < 2:
            p["skip"] = True
            p["result"] = "lemma does not compile" if (pi, -1) not in tags else f"reverted: used {uses} time(s)"
            drop = True
        else:
            for ii, it in enumerate(p["insts"]):
                if (pi, ii) not in tags:
                    p["choice"][id(it)] = None
    if drop:
        open(wp, "wb").write(src0)
        es = edits()
        kept = batch.apply_batch(mod, wp, es) if es else []
        tags = {e["tag"] for e in kept}
    return tags


def run_au(mod, out):
    env = dict(os.environ, PACLIB_SOURCE_ROOT=ROOT)
    if A2:
        gp = out.replace(".json", ".groups.json")
        subprocess.run([sys.executable, os.path.join(os.path.dirname(__file__), "groups.py"), mod, ROOT, gp], check=True)
        env["PACLIB_AU_GROUPS"] = gp
        # few pairs per file, so step copies (route c) may be larger than in A1
        env.setdefault("PACLIB_AU_COPY_MAX", "300000")
    r = subprocess.run(["lake", "env", ".lake/build/bin/paclib", "au", "--max", "30000", "--pairs", "1000", "--seconds", os.environ.get("PACLIB_AU_SECONDS", "600"),
                        "--out", out] + work.lean_args(mod) + [mod], env=env, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"au failed:\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    return json.load(open(out))


def uses_of(src, name):
    """Occurrences of `name` in the file other than its own declaration line."""
    pat = re.compile(r"(?:(?<=_root_\.)|(?<![\w.']))" + re.escape(name) + r"(?![\w'])")
    return sum(len(pat.findall(l)) for l in src.split("\n") if not re.match(r"theorem " + re.escape(name) + r"\b", l))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mod")
    ap.add_argument("--report", help="the first round's report (default: run the antiunifier)")
    ap.add_argument("--rounds", type=int, default=2)
    a = ap.parse_args()
    mod = a.mod
    rel = work.rel(mod)
    wp = os.path.join(ROOT, rel)
    inp = os.path.join(IN, rel)
    if not os.path.exists(inp):
        if IN != ".lake/a1/in":
            sys.exit(f"no H-form input {inp}")
        os.makedirs(os.path.dirname(inp), exist_ok=True)
        shutil.copy(wp, inp)
    shutil.copy(inp, wp)
    os.makedirs(DATA, exist_ok=True)
    src_in = open(wp, "rb").read()
    before = hoist.census(mod, ROOT)
    log, tried, names, ncands = [], set(), set(), []
    if A2 and os.environ.get("PACLIB_A2_RUNS", "1") == "1":
        # repeated runs of tactics first (scripts/au/runs.py), then the rounds on the units
        import runs
        for x in runs.merge_runs(mod, names, log=lambda s: print(s, flush=True)):
            log.append(x)
    for rnd in range(a.rounds):
        if rnd == 0 and a.report:
            rep = json.load(open(a.report))
        else:
            rep = run_au(mod, f"{DATA}/{mod}.round{rnd + 1}.json")
        ncands.append(len(rep["candidates"]))
        src0 = open(wp, "rb").read()
        f = File(src0)
        gs = group(rep, tried, names)
        plans = plan(rep, f, gs, set(names))
        # a lemma left out because a better one took its instances is tried again next round
        tried |= {p["g"]["source"] for p in plans if not p["skip"]}
        tags = apply(mod, wp, src0, plans)
        nkept = 0
        for pi, p in enumerate(plans):
            uses = [(it["u"]["decl"].split(".")[-1], it["u"]["kind"], it["u"]["step"]) for ii, it in enumerate(p["insts"])
                    if (pi, ii) in tags]
            forms = [it["cands"][p["choice"][id(it)]][2].decode().strip()[:160] for ii, it in enumerate(p["insts"])
                     if (pi, ii) in tags and p["choice"].get(id(it)) is not None]
            res = p.get("result") or ("kept, used %d times" % len(uses) if not p["skip"] else
                                      "skipped: fewer than two instances can be rewritten")
            if res == "lemma does not compile" and p.get("rec", {}).get("error"):
                res += ": " + p["rec"]["error"][:300]
            if res.startswith("kept"):
                names.add(p["name"])
                nkept += 1
            log.append(dict(round=rnd + 1, lemma=p["name"], statement=p["g"]["source"], proof=p["g"]["proof"],
                            route=p["g"]["route"], premises=p["g"]["premises"], instances=len(p["insts"]),
                            result=res, uses=uses, forms=forms,
                            notes=[dict(decl=it["u"]["decl"], kind=it["u"]["kind"], step=it["u"]["step"],
                                        app=it["app"], why=it.get("why"), errors=it.get("errors"))
                                   for it in p["insts"]]))
            print(f"round {rnd + 1}: {p['name']}: {res}  [{p['g']['source'][:100]}]", flush=True)
        if nkept == 0:
            break
    # uses at the end: a lemma whose uses a later lemma absorbed may now be used only in that
    # lemma's proof (kept: it is a building block), or not at all (removed)
    final = open(wp, encoding="utf-8").read()
    for x in log:
        if not x["result"].startswith("kept"):
            continue
        n = uses_of(final, x["lemma"])
        x["finalUses"] = n
        x["usedBy"] = sorted({y["lemma"] for y in log if y["result"].startswith("kept") and y is not x
                              and re.search(r"(?:(?<=_root_\.)|(?<![\w.']))" + re.escape(x["lemma"]) + r"(?![\w'])", y["proof"] or "")})
    rc0, e0, O, _ = work.extract(mod, None, "/tmp/a1-lemmas-orig")
    rc1, e1, P, _ = work.extract(mod, ROOT, "/tmp/a1-lemmas-new")
    hyg = lambda t: re.sub(r"\._@\.[^\s:()]*?\._hyg\.\d+", "", t)
    on = {r["name"]: hyg(r["type"]) for r in O}
    pn = {r["name"]: hyg(r["type"]) for r in P}
    changed = [x for x in on if pn.get(x) != on[x]]
    after = hoist.census(mod, ROOT)
    hf = lambda c: {x["theorem"] for x in c["hformList"] if x["hform"]}
    left = sorted(hf(before) - hf(after))
    kept = [x for x in log if x["result"].startswith("kept")]
    res = dict(module=mod, elabErrors=e1, statementsChanged=changed, hformBefore=before["hform"],
               hformAfter=after["hform"], leftHForm=left, tacticTheorems=after["tacticTheorems"],
               candidates=ncands, lemmasTried=len(log), lemmasKept=len(kept),
               uses=sum(x.get("finalUses", 0) for x in kept), lemmas=log)
    os.makedirs(OUT, exist_ok=True)
    json.dump(res, open(f"{OUT}/{mod}.json", "w"), indent=1, ensure_ascii=False)
    os.makedirs(EDITS, exist_ok=True)
    open(f"{EDITS}/{mod}.patch", "w").writelines(difflib.unified_diff(
        src_in.decode().splitlines(keepends=True), final.splitlines(keepends=True),
        fromfile=f"a/{rel}", tofile=f"b/{rel}"))
    print(json.dumps({k: v for k, v in res.items() if k != "lemmas"}, ensure_ascii=False))
    for x in kept:
        print(f"  {x['lemma']}: {x['finalUses']} use(s){' (in ' + ', '.join(x['usedBy']) + ')' if x['usedBy'] else ''}")


if __name__ == "__main__":
    main()
