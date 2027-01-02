#!/usr/bin/env python3
"""A3: factor out statements that are the same up to renaming variables (docs/A1.md §12).

For one file, from its H-form input (.lake/a1/in, or .lake/heldout/in with --heldout):

1. `paclib same` lists the groups of statements (theorems, and H-form steps lifted to closed
   statements over what they use) that are alpha-equivalent.
2. Each group is factored out:
   * when a member is a theorem, the first such theorem is the lemma, and every member after it
     calls it;
   * otherwise a new lemma, `theorem NAME : STATEMENT := by intro …; PROOF`, goes before the
     first member's declaration, with the shortest of the members' own proofs (the next shortest
     when it does not compile, up to three).
   Each member then becomes one call: a step `have s : T := @L a₁ … aₙ`, a theorem
   `exact @L a₁ … aₖ` (or `apply L <;> assumption`).
3. Everything is applied and compiled together (`batch.apply_batch`); a call that does not
   compile is tried with its fallback, then left as it was. A new lemma is kept when at least
   two members call it, an existing theorem when at least one does.
4. The gate: the file compiles, no original statement changes, no theorem leaves H-form.

There is no filter on how deep or how long a lemma is.

usage: same.py MODULE [--heldout]
Writes data/a3/[heldout/]lemmas/MODULE.json and scripts/au/a3/[heldout/]edits/MODULE.patch.
"""
import argparse, difflib, json, os, re, shutil, subprocess, sys

HERE = os.path.dirname(__file__)
sys.path[:0] = [os.path.join(HERE, "..", "e1"), os.path.join(HERE, "..", "c1")]
import work  # noqa: E402
import hoist  # noqa: E402
import batch  # noqa: E402
import importlib.util  # noqa: E402
_spec = importlib.util.spec_from_file_location("au_lemmas", os.path.join(HERE, "lemmas.py"))
L = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(L)

ROOT = hoist.ROOT


def run_same(mod, out):
    env = dict(os.environ, PACLIB_SOURCE_ROOT=ROOT)
    r = subprocess.run(["lake", "env", ".lake/build/bin/paclib", "same", "--out", out] + work.lean_args(mod) + [mod],
                       env=env, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"same failed:\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    return json.load(open(out))


def member_span(rep, f, m):
    """Lines [s, e) of a member: the step, or the theorem."""
    dl = L.decl_lines(rep, f, m["decl"])
    if not dl:
        return None
    a, b = dl
    if m["kind"] == "theorem":
        return a, b
    # the `have NAME`s of the declaration that are not inside another `have`'s proof, in order
    # (as Paclib/Tactic/AU/Units.lean counts them: a step inside a `·` block or a `refine` counts)
    same, inside = [], -1
    for ln in range(a + 1, b):
        # `have : T` is the step `this`
        mm = re.match(r"(\s*(?:·\s*)?)have(?:\s+(" + L.IDENT + r")|\s*(?=:))", f.lines[ln])
        if not mm or ln < inside:
            continue
        ind = len(mm.group(1))
        e = f.extent(ln, ind, b)
        inside = e
        if (mm.group(2) or "this") == m["step"]:
            same.append((ln, e))
    if m["stepOcc"] >= len(same):
        return None
    return same[m["stepOcc"]]


def proof_start(f, s, e):
    """Line and column of the step's `:=`: the first one outside brackets (`(α := ℝ)` is not) that
    does not belong to a `let` in the statement (`have h : let x := a; P x := …`)."""
    depth, lets = 0, 0
    for j in range(s, e):
        line = f.lines[j]
        k = 0
        while k < len(line):
            c = line[k]
            if line.startswith("--", k):
                break
            if c in "([{⟨":
                depth += 1
            elif c in ")]}⟩":
                depth -= 1
            elif depth == 0 and re.match(r"(?<![\w'.])let\s", line[k:]) and (k == 0 or not re.match(r"[\w'.]", line[k - 1])):
                lets += 1
            elif depth == 0 and line.startswith(":=", k):
                if lets:
                    lets -= 1
                else:
                    return j, k
            k += 1
    return None


def replace_proof(f, s, e, new):
    p = proof_start(f, s, e)
    if not p:
        return None
    j, k = p
    return (f.byte_col(j, k), f.off(e), (new.rstrip("\n") + "\n").encode())


def proof_text(f, s, e):
    """The proof of the step on lines [s, e), as tactic lines indented by two."""
    p = proof_start(f, s, e)
    if not p:
        return None
    j, k = p
    first = f.lines[j][k + 2:].strip()
    rest = f.lines[j + 1:e]
    body = ([first] if first else []) + rest
    body = [l for l in body]
    if not body:
        return None
    # dedent the following lines
    ind = min((L.indent(l) for l in rest if l.strip()), default=0)
    rest = [l[ind:] if l.strip() else "" for l in rest]
    if first.startswith("by"):
        head = first[2:].strip()
        lines = ([head] if head else []) + rest
    else:
        lines = ["exact " + first] + ["  " + l for l in rest] if first else ["exact"] + rest
    lines = [l for l in lines]
    while lines and not lines[-1].strip():
        lines.pop()
    return "\n".join("  " + l if l.strip() else "" for l in lines)


def decl_start(f, ln):
    """Start of the declaration on line ln, with its attributes, docstring and `… in` prefixes
    (`omit … in`, `include … in`, `set_option … in`)."""
    j = ln
    while j > 0:
        prev = f.lines[j - 1]
        if prev.startswith("@["):
            j -= 1
        elif re.match(r"(omit|include|set_option|open|variable|attribute)\b.*\bin\s*$", prev):
            j -= 1
        elif prev.rstrip().endswith("-/"):
            k = j - 1
            while k >= 0 and "/--" not in f.lines[k] and not (k < j - 1 and "-/" in f.lines[k]):
                k -= 1
            if k >= 0 and "/--" in f.lines[k]:
                j = k
            else:
                break
        else:
            break
    return f.off(j)


def included_at(f, ln):
    """The section variables an `include` puts into every declaration at line ln (those not
    `omit`ted since, in sections and namespaces still open there)."""
    frames = [set()]
    for line in f.lines[:ln]:
        if re.match(r"(section|namespace|noncomputable section)\b", line):
            frames.append(set())
        elif re.match(r"end\b", line) and len(frames) > 1:
            frames.pop()
        elif re.match(r"(include|omit)\b", line) and not re.search(r"\bin\s*$", line):
            names = set(re.findall(r"(?<![\w.'\[(])(" + L.IDENT + r")", line.split(None, 1)[1] if " " in line else ""))
            if line.startswith("include"):
                frames[-1] |= names
            else:
                for fr in frames:
                    fr -= names
    return sorted(set().union(*frames))


def arg_text(a, name=None):
    name = name if name is not None else a["name"]
    if a["inst"]:
        return "_"
    if name:
        return name
    return "(by assumption)" if a["prop"] else "_"


def call_args(m, lemma=None):
    """The arguments of a step member's call: its closure, in the canonical order, or in the order
    of `lemma`'s own binders when the lemma is an existing theorem."""
    xs = [arg_text(a) for a in m["args"]]
    lets = {i for i, a in enumerate(m["args"]) if a.get("let")}
    if lemma is not None and lemma.get("perm"):
        # a step whose own type starts with `∀`s passes the leading arguments only, when the
        # theorem's binders that are not in the step's closure come last
        perm, n = lemma["perm"], len(xs)
        j = sum(1 for k in perm if k < n)
        if any(k >= n for k in perm[:j]):
            return None
        return [xs[k] for k in perm[:j] if k not in lets]
    return [x for i, x in enumerate(xs) if i not in lets]


def theorem_call(m, name, lemma=None):
    """A theorem member's proof calling `name`: the binders after the colon introduced, then the
    call. Returns the tactic lines."""
    seen, names, intro = set(), {}, []
    for i, k in enumerate(m["perm"]):
        first = k not in seen
        seen.add(k)
        a = m["args"][k]
        if i < m["nsig"]:
            if first:
                names[k] = a["name"]
            continue
        if first:
            names[k] = a["name"] or f"x_a3_{k}"
            intro.append(names[k])
        else:
            intro.append("_")
    xs = [arg_text(a, names.get(k, a["name"])) for k, a in enumerate(m["args"])]
    if lemma is not None and lemma.get("perm"):
        xs = [xs[k] for k in lemma["perm"]]
    head = [f"intro {' '.join(intro)}"] if intro else []
    return head + [f"exact @{name} {' '.join(xs)}".rstrip()]


def uses_name(text, name):
    """Whether the text uses the name, as a whole name or as its last component (`Condition.le_k`
    would capture `le_k` inside `namespace Condition`)."""
    last = name.split(".")[-1]
    return any(re.search(r"(?<![\w'])" + re.escape(x) + r"(?![\w'])", text) for x in {name, last})


def choose_name(g, taken, free=lambda n: True):
    """The lemma's name (A4): the naming tool's first suggestion (`#suggest_name`,
    Paclib/Tactic/Naming) that no constant has (`paclib same` checks the environment) and that
    `free` accepts; else the old name made from the head constants, with a number when needed."""
    for c in g.get("names") or []:
        n = c["name"]
        if not c.get("taken") and n not in taken and free(n):
            taken.add(n)
            return n
    name, base, k = g["name"], g["name"], 2
    while name in taken or not free(name):
        name, k = f"{base}_{k}", k + 1
    taken.add(name)
    return name


def pos(rep, f, m):
    sp = member_span(rep, f, m)
    return sp[0] if sp else 10 ** 9


def plan(rep, f, groups, taken):
    plans, used = [], []
    groups = sorted(groups, key=lambda g: -len(g["members"]))
    for gi, g in enumerate(groups):
        ms = sorted(g["members"], key=lambda m: pos(rep, f, m))
        thms = [m for m in ms if m["kind"] == "theorem"]
        p = dict(g=g, insts=[], skip=False, choice={})
        if thms:
            t = thms[0]
            tl = L.decl_lines(rep, f, t["decl"])
            if not tl:
                continue
            p.update(reuse=True, name=t["decl"].split(".")[-1], lemma_decl=t["decl"], lemma=t, need=1, text=b"", at=0)
            callees = [m for m in ms if m is not t]
        else:
            if not g.get("source"):
                plans.append(dict(p, skip=True, name=g["name"], result="statement does not print back",
                                  insts=[dict(m=m, why="", cands=[]) for m in ms]))
                continue
            name = choose_name(g, taken, lambda n: not uses_name(f.src.decode(), n))
            # the members' own proofs, shortest first
            proofs = []
            for m in ms:
                sp = member_span(rep, f, m)
                if not sp or m["kind"] != "step":
                    continue
                t = proof_text(f, *sp)
                if t is None:
                    continue
                names = [a["name"] or g["binders"][i] for i, a in enumerate(m["args"])]
                # a hypothesis merged into another of the same type keeps its name
                extra = "".join(f"  have {a} := {b}\n" for a, b in (x for x in m["merged"] if x)
                                if a not in names)
                proofs.append((len(t), extra + t, names))
            proofs.sort(key=lambda x: x[0])
            if not proofs:
                plans.append(dict(p, skip=True, name=name, result="no proof text found",
                                  insts=[dict(m=m, why="", cands=[]) for m in ms]))
                continue
            texts = []
            first = min(L.decl_lines(rep, f, m["decl"])[0] for m in ms if L.decl_lines(rep, f, m["decl"]))
            # the lemma is closed: a section variable that an `include` would add is left out
            inc = included_at(f, first)
            pre = [f"omit {' '.join(inc)} in\n", ""] if inc else [""]
            for _, t, names in proofs[:3]:
                intro = ("  intro " + " ".join(names) + "\n") if names else ""
                for o in pre:
                    texts.append(f"{o}/-- Found by the antiunifier (A3, the same statement up to renaming). -/\n"
                                 f"theorem {name} : {g['source']} := by\n{intro}{t}\n\n".encode())
            p.update(reuse=False, name=name, need=2, texts=texts, ti=0, text=texts[0], at=decl_start(f, first))
            callees = ms
        # the lemma's full name, for callers outside its namespace
        if p.get("reuse"):
            full = p["lemma_decl"]
        else:
            ns = ms[0].get("ns") or ""
            ns = "" if ns == "[anonymous]" else ns
            full = f"{ns}.{p['name']}" if ns else p["name"]
        p["full"] = full
        for m in callees:
            name = p["name"]
            # the short name where the caller sits in the lemma's namespace
            lns = full.rpartition(".")[0]
            cns = m.get("ns") or ""
            if lns and not (cns + ".").startswith(lns + "."):
                name = "_root_." + full
            sp = member_span(rep, f, m)
            if not sp:
                p["insts"].append(dict(m=m, why="not found in the file", cands=[]))
                continue
            if p.get("reuse") and pos(rep, f, m) <= L.decl_lines(rep, f, p["lemma_decl"])[1] - 1:
                p["insts"].append(dict(m=m, why="before or inside the theorem it would call", cands=[]))
                continue
            s, e = sp
            if m["kind"] == "theorem" and re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:protected\s+)?alias\b", " ".join(f.lines[s:s + 2])):
                p["insts"].append(dict(m=m, why="already factored: an alias of the lemma", cands=[], alias=True))
                continue
            if m["kind"] == "theorem":
                ps = proof_start(f, s, e)
                st = f.byte_col(*ps) if ps else None
                if st is None:
                    p["insts"].append(dict(m=m, why="proof not found", cands=[]))
                    continue
                lem = p.get("lemma")
                tries = ["\n  ".join(theorem_call(m, name, lem)), f"intros\n  apply {name} <;> assumption",
                         f"apply {name} <;> assumption"]
                es = [(st, f.off(e), f":= by\n  {x}\n".encode()) for x in tries]
            else:
                xs = call_args(m, p.get("lemma"))
                # a term-mode declaration whose only `by` is this step's keeps one (else the
                # census no longer counts it as a tactic proof, and it leaves H-form)
                da, db = L.decl_lines(rep, f, m["decl"])
                outside = "\n".join(f.lines[da:s] + f.lines[e:db])
                ps = proof_start(f, s, e)
                own_by = ps and f.lines[ps[0]][ps[1] + 2:].strip().startswith("by")
                keep_by = own_by and not re.search(r"\bby\b", outside)
                call = f"@{name} {' '.join(xs)}".rstrip() if xs is not None else None
                tries = ([f":= by exact {call}" if keep_by else f":= {call}"] if call else []) + \
                    [f":= by grind [{name}]", f":= by simp [{name}]"]
                es = [replace_proof(f, s, e, t) for t in tries]
                es = [x for x in es if x]
            span = (min(x[0] for x in es), max(x[1] for x in es))
            if any(a < span[1] and span[0] < b for a, b in used):
                p["insts"].append(dict(m=m, why="overlaps another group's call", cands=[]))
                continue
            p["insts"].append(dict(m=m, why="", cands=es, span=span))
        live = [i for i in p["insts"] if i["cands"]]
        if len(live) < p["need"]:
            p["skip"] = True
            p["result"] = ("already factored: the others are aliases of it"
                           if p.get("reuse") and p["insts"] and all(i.get("alias") for i in p["insts"])
                           else "too few members can be rewritten")
        else:
            for i in live:
                used.append(i["span"])
                p["choice"][id(i)] = 0
        plans.append(p)
    return plans


def apply(mod, wp, src0, plans, compile=None):
    def edits():
        es = []
        for pi, p in enumerate(plans):
            if p["skip"]:
                continue
            if p["text"]:
                es.append(dict(start=p["at"], end=p["at"], text=p["text"], tag=(pi, -1), rec=p))
            for ii, it in enumerate(p["insts"]):
                c = p["choice"].get(id(it))
                if it["cands"] and c is not None and c < len(it["cands"]):
                    a, b, t = it["cands"][c]
                    es.append(dict(start=a, end=b, text=t, tag=(pi, ii), rec=it))
        return es

    tags = set()
    for rnd in range(8):
        open(wp, "wb").write(src0)
        es = edits()
        kept = batch.apply_batch(mod, wp, es, compile=compile) if es else []
        tags = {e["tag"] for e in kept}
        for e in es:
            if e["tag"] not in tags and e.get("error") and isinstance(e.get("rec"), dict):
                e["rec"].setdefault("errors", []).append(e["error"][:200])
        again = False
        for pi, p in enumerate(plans):
            if p["skip"]:
                continue
            ok = not p["text"] or (pi, -1) in tags
            if not ok:
                # the next shortest proof
                if p["ti"] + 1 < len(p["texts"]):
                    p["ti"] += 1
                    p["text"] = p["texts"][p["ti"]]
                    again = True
                continue
            for ii, it in enumerate(p["insts"]):
                c = p["choice"].get(id(it))
                if c is None or (pi, ii) in tags:
                    continue
                if c + 1 < len(it["cands"]):
                    p["choice"][id(it)] = c + 1
                    again = True
                else:
                    p["choice"][id(it)] = None
        if not again:
            break
    drop = False
    for pi, p in enumerate(plans):
        if p["skip"]:
            continue
        uses = sum((pi, ii) in tags for ii in range(len(p["insts"])))
        if (p["text"] and (pi, -1) not in tags) or uses < p["need"]:
            p["skip"] = True
            p["result"] = "lemma does not compile" if p["text"] and (pi, -1) not in tags else f"reverted: used {uses} time(s)"
            drop = True
        else:
            for ii, it in enumerate(p["insts"]):
                if (pi, ii) not in tags:
                    p["choice"][id(it)] = None
    if drop:
        open(wp, "wb").write(src0)
        es = edits()
        kept = batch.apply_batch(mod, wp, es, compile=compile) if es else []
        tags = {e["tag"] for e in kept}
    return tags


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mod")
    ap.add_argument("--heldout", action="store_true")
    a = ap.parse_args()
    mod = a.mod
    IN = ".lake/heldout/in" if a.heldout else ".lake/a1/in"
    DATA = "data/a3/heldout" if a.heldout else "data/a3"
    EDITS = "scripts/au/a3/heldout/edits" if a.heldout else "scripts/au/a3/edits"
    rel = work.rel(mod)
    wp, inp = os.path.join(ROOT, rel), os.path.join(IN, rel)
    if not os.path.exists(inp):
        sys.exit(f"no H-form input {inp}")
    shutil.copy(inp, wp)
    os.makedirs(f"{DATA}/lemmas", exist_ok=True)
    src0 = open(wp, "rb").read()
    before = hoist.census(mod, ROOT)
    rep = run_same(mod, f"{DATA}/{mod}.same.json")
    f = L.File(src0)
    plans = plan(rep, f, rep["groups"], set())
    tags = apply(mod, wp, src0, plans)
    log = []
    for pi, p in enumerate(plans):
        calls = [(it["m"]["decl"].split(".")[-1], it["m"]["kind"], it["m"]["step"]) for ii, it in enumerate(p["insts"]) if (pi, ii) in tags]
        res = p.get("result") or (f"kept, called {len(calls)} times" if not p["skip"] else "skipped")
        log.append(dict(lemma=p["name"], full=p.get("full", p["name"]), new=not p.get("reuse", False), statement=p["g"].get("source") or p["g"]["display"],
                        members=len(p["g"]["members"]), result=res, calls=calls,
                        proof=(p["text"].decode() if p.get("text") and not p["skip"] else ""),
                        notes=[dict(decl=it["m"]["decl"], kind=it["m"]["kind"], step=it["m"]["step"],
                                    why=it.get("why"), errors=it.get("errors")) for it in p["insts"]]))
        print(f"{p['name']}: {res}  [{(p['g'].get('source') or p['g']['display'])[:100]}]", flush=True)
    final = open(wp, encoding="utf-8").read()
    rc0, e0, O, _ = work.extract(mod, None, "/tmp/a3-orig")
    rc1, e1, P, _ = work.extract(mod, ROOT, "/tmp/a3-new")
    hyg = lambda t: re.sub(r"\._@\.[^\s:()]*?\._hyg\.\d+", "", t)
    on = {r["name"]: hyg(r["type"]) for r in O}
    pn = {r["name"]: hyg(r["type"]) for r in P}
    changed = [x for x in on if pn.get(x) != on[x]]
    after = hoist.census(mod, ROOT)
    hf = lambda c: {x["theorem"] for x in c["hformList"] if x["hform"]}
    left = sorted(hf(before) - hf(after))
    kept = [x for x in log if x["result"].startswith("kept")]
    found = sum(len(g["members"]) for g in rep["groups"])
    res = dict(module=mod, elabErrors=e1, statementsChanged=changed, hformBefore=before["hform"],
               hformAfter=after["hform"], leftHForm=left, tacticTheorems=after["tacticTheorems"],
               statements=rep["statements"], groups=len(rep["groups"]), members=found,
               lemmasNew=sum(1 for x in kept if x["new"]), lemmasReused=sum(1 for x in kept if not x["new"]),
               calls=sum(len(x["calls"]) for x in kept), lemmas=log)
    json.dump(res, open(f"{DATA}/lemmas/{mod}.json", "w"), indent=1, ensure_ascii=False)
    os.makedirs(EDITS, exist_ok=True)
    open(f"{EDITS}/{mod}.patch", "w").writelines(difflib.unified_diff(
        src0.decode().splitlines(keepends=True), final.splitlines(keepends=True), fromfile=f"a/{rel}", tofile=f"b/{rel}"))
    print(json.dumps({k: v for k, v in res.items() if k != "lemmas"}, ensure_ascii=False))


if __name__ == "__main__":
    main()
