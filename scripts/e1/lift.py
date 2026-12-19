"""E1 batches: main-chain steps whose proof starts with `intro`/`rintro` become lemmas (SPEC §8,
the owner's rule of 2026-12-16; steps that only contain an `obtain` are left as they are).

For each such step (from `paclib shape`), with the variables and hypotheses its proof uses:

* skip it when it uses more than E1_LIFT_CAP (default 8, approved 2026-12-16; instances and type
  variables not counted; type variables become implicit binders), when its proof is only `exact f …` of
  a theorem of the same file (a restatement), or when a name it needs is inaccessible;
* first ask `exact?` for an existing lemma: if one proves it, the step's proof becomes that call
  (`by exact …`) and no lemma is made;
* otherwise insert `lemma e1_N (binders) : T := by <the step's proof>` before the theorem and
  make the step `have h : T := e1_N args`. Steps with the same binders and statement share one
  lemma. A step that uses an earlier lifted step gets it back as a `have` inside the lemma.

Each change is kept only if the file still compiles (scripts/e1/batch.py). Rounds repeat until
nothing changes. Usage: python3 scripts/e1/lift.py MODULE [--no-search]
"""
import argparse, json, os, re, subprocess, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, HERE)
import work  # noqa: E402
import batch  # noqa: E402
from shape import shape, ROOT  # noqa: E402

DECL = re.compile(rb"\n(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(theorem|lemma|def|example|instance|abbrev) ")
OUT = "data/e1/lift"


def decl_start(src, pos):
    starts = [m.start() + 1 for m in DECL.finditer(src) if m.start() + 1 <= pos]
    a = max(starts, default=0)
    before = src[:a].rstrip()
    if before.endswith(b"-/"):
        d = before.rfind(b"/--")
        if d >= 0 and src[d:a].count(b"-/") == 1:
            a = d
    return a


CAP = int(os.environ.get("E1_LIFT_CAP", "8"))


def is_tyvar(b):
    return not b["prop"] and not b["inst"] and re.match(r"(Type|Sort)\b", b["type"].strip()) is not None


def binder_text(b):
    if b["inst"]:
        return f"[{b['type']}]"
    if is_tyvar(b) and b["accessible"]:
        return f"{{{b['name']} : {b['type']}}}"
    if not b["accessible"]:
        return f"(_ : {b['type']})"
    return f"({b['name']} : {b['type']})"


def arg_text(b):
    return b["name"] if b["accessible"] else "(by assumption)"


def body_of(proof):
    """The tactics of a `by` block, re-indented by 2 for a top-level lemma."""
    t = proof.decode()
    assert t.startswith("by")
    rest = t[2:]
    if not rest.strip():
        return None
    first, _, tail = rest.partition("\n")
    lines = ([first.strip()] if first.strip() else []) + [l for l in tail.split("\n")]
    ind = min((len(l) - len(l.lstrip()) for l in lines[1 if first.strip() else 0:] if l.strip()), default=0)
    out = []
    for i, l in enumerate(lines):
        if i == 0 and first.strip():
            out.append("  " + l)
        else:
            out.append("  " + l[ind:] if l.strip() else "")
    return "\n".join(out).rstrip()


def local_decls(src):
    return set(m.group(1).decode() for m in re.finditer(rb"(?:theorem|lemma|def) ([^\s:({\[]+)", src))


def search(mod, wp, src, cands):
    """exact? on each candidate statement, placed before its theorem. Returns {i: 'exact …'}."""
    if not cands:
        return {}
    ins = sorted(((decl_start(src, c["range"][0]), i) for i, c in enumerate(cands)), reverse=True)
    new = src
    for pos, i in ins:
        c = cands[i]
        t = (f"#print \"E1MARK {i}\"\nset_option maxHeartbeats 100000 in\n"
             f"example {' '.join(binder_text(b) for b in c['binders'])} : {c['type']} := by exact?\n\n").encode()
        new = new[:pos] + t + new[pos:]
    tmp = wp[:-5] + ".e1search.lean"
    open(tmp, "wb").write(new)
    r = subprocess.run(["lake", "env", "lean"] + work.lean_args(mod) + [tmp], capture_output=True, text=True)
    os.remove(tmp)
    out = r.stdout + r.stderr
    found = {}
    # messages come in file order: each marker, then what its `exact?` said
    parts = re.split(r"E1MARK (\d+)", out)
    for k in range(1, len(parts) - 1, 2):
        i, msg = int(parts[k]), parts[k + 1]
        m = re.search(r"Try this:\s*(?:\[apply\]\s*)?(exact [^\n]+(?:\n {4,}[^\n]+)*)", msg)
        if m:
            txt = " ".join(m.group(1).split())
            if "sorry" not in txt and len(txt) <= 106:
                found[i] = txt
    return found


def round_(mod, wp, n0, done, log, use_search):
    src = open(wp, "rb").read()
    d = shape(mod)
    if d["elabErrors"]:
        sys.exit("the working copy has elaboration errors")
    locals_ = local_decls(src)
    cands = []
    for c in d["lifts"]:
        if re.match(r"(.*\.)?e1_\d+$", c["decl"]):
            continue
        # the owner's rule (2026-12-16): only steps whose proof begins with an intro
        if not c.get("intro"):
            continue
        bs = c["binders"]
        if "✝" in c["type"] or any("✝" in b["type"] for b in bs):
            continue
        key = (c["decl"], c["line"], c["type"])
        if key in done:
            continue
        # a binder that is an earlier lifted step of the same theorem comes back as a `have`
        pre = []
        keep = []
        for b in bs:
            lk = (c["decl"], b["name"])
            if b["prop"] and lk in done.get("steps", {}):
                pre.append(f"have {b['name']} : {b['type']} := {done['steps'][lk]}")
            else:
                keep.append(b)
        if len([b for b in keep if not b["inst"] and not is_tyvar(b) and not b.get("let")]) > CAP:
            continue
        # a `let`/`set` variable is defined in the statement (`let c : τ := v; …`), so that the
        # proof still sees its definition (the owner's decision of 2026-12-18); binders after the
        # first one go into the statement as `∀`s
        lets = [i for i, b in enumerate(keep) if b.get("let")]
        if lets:
            tailb = keep[lets[0]:]
            if any(b["let"] and not b.get("value") for b in tailb) or \
                    any(b["inst"] or is_tyvar(b) or not b["accessible"] for b in tailb):
                continue
        if any(not b["accessible"] and not b["prop"] and not b["inst"] for b in keep):
            continue
        proof = src[c["proof"][0]:c["proof"][1]]
        body = body_of(proof)
        if body is None:
            continue
        tail = [l.strip() for l in body.split("\n") if l.strip() and not re.match(r"(intro|rintro|intros)\b", l.strip())]
        if len(tail) == 1 and tail[0].startswith("exact "):
            f = tail[0][6:].split()[0].strip("(@")
            if f in locals_:
                continue
        # a shallow step (one automation call with no lemma list) only gets a library name, not a
        # lemma of its own: it is a signpost (SPEC §8, why inline shallow steps)
        shallow = len(tail) == 1 and re.fullmatch(r"(grind|simp|simp_all|omega|linarith|nlinarith|positivity|norm_num|decide|aesop|tauto|ring|grind only|simpa|trivial|assumption)", tail[0]) is not None
        # binders that neither the statement, the proof text nor another binder mentions
        def mentioned(nm, others):
            pat = r"(?<![\w.'])" + re.escape(nm) + r"(?![\w'₀-₉])"
            return re.search(pat, c["type"] + "\n" + body + "\n" + "\n".join(pre)) or any(re.search(pat, o["type"] + " " + (o.get("value") or "")) for o in others)
        keep = [b for b in keep if b["inst"] or not b["accessible"] or mentioned(b["name"], [o for o in keep if o is not b])]
        # the statement as the author wrote it, when the step has one (approved 2026-12-16)
        hdr = src[c["range"][0]:c["proof"][0]].decode()
        m = re.match(r"\s*have\s+[^\s:]+\s*((?:\([^)]*\)\s*|\{[^}]*\}\s*)*):\s*(.*?)\s*:=\s*$", hdr, re.S)
        if m and not m.group(1).strip() and m.group(2).strip() and \
                (c["decl"], c["line"], m.group(2).strip()) not in done:
            # (tried and reverted before: fall back to the printed statement)
            c = dict(c, type=m.group(2).strip(), printed=c["type"])
        cands.append(dict(c, binders=keep, pre=pre, body=body, shallow=shallow))
    names = {(c["decl"], src[c["range"][0]:c["proof"][0]].decode().split(":")[0].split()[-1]) for c in cands}
    cands = [c for c in cands if not any(b["prop"] and (c["decl"], b["name"]) in names for b in c["binders"])]
    if not cands:
        return 0, n0
    found = search(mod, wp, src, cands) if use_search else {}
    edits = []
    by_key = {}
    n = n0
    for i, c in enumerate(cands):
        hdr_end = c["proof"][0]
        if c["shallow"] and i not in found:
            continue
        if i in found:
            edits.append(dict(start=c["proof"][0], end=c["proof"][1], text=f"by {found[i]}".encode(),
                              rec=dict(decl=c["decl"], line=c["line"], type=c["type"], result="library", call=found[i],
                                       step=src[c["range"][0]:hdr_end].decode().split(":")[0].split()[-1])))
            continue
        lets = [j for j, b in enumerate(c["binders"]) if b.get("let")]
        params = c["binders"][:lets[0]] if lets else c["binders"]
        tailb = c["binders"][lets[0]:] if lets else []
        bt = " ".join(binder_text(b) for b in params)
        stmt = "".join((f"let {b['name']} : {b['type']} := {b['value']}; " if b.get("let") else f"∀ {binder_text(b)}, ")
                       for b in tailb) + c["type"]
        k = (bt, stmt, tuple(c["pre"]))
        if k not in by_key:
            name = f"e1_{n}"
            n += 1
            pre = (f"  intro {' '.join(b['name'] for b in tailb)}\n" if tailb else "") + "".join(f"  {p}\n" for p in c["pre"])
            text = f"lemma {name} {bt} :\n    {stmt} := by\n{pre}{c['body']}\n\n".encode()
            by_key[k] = (name, decl_start(src, c["range"][0]), text)
            edits.append(dict(start=by_key[k][1], end=by_key[k][1], text=text, group=name,
                              rec=dict(lemma=name, decl=c["decl"], line=c["line"], type=c["type"], result="lemma")))
        name = by_key[k][0]
        call = " ".join([name] + [arg_text(b) for b in c["binders"] if not b["inst"] and not is_tyvar(b) and not b.get("let")])
        edits.append(dict(start=c["proof"][0], end=c["proof"][1], text=call.encode(), group=name,
                          rec=dict(lemma=name, decl=c["decl"], line=c["line"], type=c["type"], result="use", call=call,
                                   step=src[c["range"][0]:hdr_end].decode().split(":")[0].split()[-1])))
    kept = batch.apply_batch(mod, wp, edits)
    ids = {id(e) for e in kept}
    nk = 0
    for e in edits:
        r = dict(e["rec"])
        if id(e) not in ids:
            r["result"] = "reverted " + r["result"]
        else:
            nk += 1
            if r["result"] in ("use", "library"):
                done.setdefault("steps", {})[(r["decl"], r["step"])] = r["call"] if r["result"] == "use" else "by " + r["call"]
        done[(r["decl"], r["line"], r["type"])] = True
        log.append(r)
        print(f"{r['decl']} line {r['line']}: {r['result']}  [{r.get('call', r.get('lemma', ''))[:80]}]", flush=True)
    return nk, n


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mod")
    ap.add_argument("--no-search", action="store_true")
    ap.add_argument("--rounds", type=int, default=3)
    a = ap.parse_args()
    wp = os.path.join(ROOT, work.rel(a.mod))
    src = open(wp, "rb").read()
    n = 1 + max([int(x) for x in re.findall(rb"\blemma e1_(\d+)", src)] or [0])
    done, log = {}, []
    for i in range(a.rounds):
        k, n = round_(a.mod, wp, n, done, log, not a.no_search)
        # a second round always runs: steps whose source-text statement was reverted are tried
        # again with the printed statement
        if k == 0 and i >= 1:
            break
    os.makedirs(OUT, exist_ok=True)
    json.dump(log, open(f"{OUT}/{a.mod}.json", "w"), indent=1, ensure_ascii=False)


if __name__ == "__main__":
    main()
