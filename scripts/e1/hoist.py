#!/usr/bin/env python3
"""E1 Stage B, piece 1: hoist nested `have`/`obtain` steps into the main chain (SPEC §8, E1).

For MODULE, the census (`paclib census --no-closure --max-prove 0`) lists every step nested in
another step's proof, with the variables it uses that the main-chain step it sits in does not have
in context ("extra" variables). A nested step is moved, as text, to just before that main-chain
step:

* no extra variables: moved as it is (*hoist*);
* at most 4 extra variables, none a `let`: moved as `have h : ∀ (x : T) …, P := by intro x …; …`,
  and every later use of `h` in its old scope becomes `(h x …)` (*hoist under ∀*).

A hoisted name that is bound anywhere else in the declaration is renamed (fresh `name_h`), in
its old scope too. Each move is kept only if the file still elaborates without errors; the moves
are tried one at a time, in source order. Passes repeat (a hoisted step can carry nested steps of
its own) until nothing moves. Finally every original theorem's elaborated statement is compared
with the pinned source (as C1 does).

The working copy is .lake/e1/src/PATH.lean; the corpus checkout is never touched.

usage: hoist.py MODULE [--passes N]
Writes data/e1/hoist/MODULE.json (what moved, what did not and why) and
scripts/e1/edits/MODULE.hoist.patch.
"""
import argparse, difflib, json, os, re, shutil, subprocess, sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "c1"))
import work  # noqa: E402  (C1 helpers: orig_path, lean_args, extract)
sys.path.insert(0, os.path.dirname(__file__))
import batch  # noqa: E402

ROOT = ".lake/e1/src"
OUT = "data/e1/hoist"
IDENT = r"[A-Za-z_Ͱ-Ͽἀ-῿][\w'Ͱ-Ͽ₀-ₜἀ-῿!?₀-₉]*"


def census(mod, src_root):
    env = dict(os.environ, PACLIB_SOURCE_ROOT=src_root)
    out = f"/tmp/e1-hoist-{mod}.json"
    r = subprocess.run(["lake", "env", ".lake/build/bin/paclib", "census", "--no-closure",
                        "--max-prove", "0", "--out", out] + work.lean_args(mod) + [mod],
                       env=env, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"census failed:\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    return json.load(open(out))


def compiles(mod, path):
    r = subprocess.run(["lake", "env", "lean"] + work.lean_args(mod) + [path],
                       capture_output=True, text=True)
    errs = [l for l in (r.stdout + r.stderr).splitlines() if ": error" in l]
    return r.returncode == 0 and not errs, errs[:3]


def line_span(b, start, stop):
    """Byte range to cut for [start, stop): its whole lines, or None if other text shares them.
    A step right after a bullet (`· have …`) is cut up to the next line's first token, which
    then follows the bullet."""
    ls = b.rfind(b"\n", 0, start) + 1
    le = b.find(b"\n", stop)
    le = len(b) if le < 0 else le + 1
    if b[stop:le].strip():
        return None
    pre = b[ls:start]
    if pre.strip() in (b"\xc2\xb7", b"."):  # `·`
        nxt = le
        while nxt < len(b) and b[nxt:nxt + 1] in (b" ", b"\n"):
            nxt += 1
        if nxt >= len(b):
            return None
        return start, nxt
    if pre.strip():
        return None
    return ls, le


def indent_of(b, pos):
    ls = b.rfind(b"\n", 0, pos) + 1
    return pos - ls


def reindent(text, old, new):
    out = []
    for i, l in enumerate(text.split("\n")):
        if not l.strip():
            out.append(l)
            continue
        cur = len(l) - len(l.lstrip(" "))
        out.append(" " * max(0, cur - old + new) + l.lstrip(" "))
    return "\n".join(out)


def bound_names(text):
    """Names a step binds: `have NAME`, `have NAME :` (anonymous: this), obtain patterns."""
    m = re.match(r"\s*have\s+(" + IDENT + r")", text)
    if text.lstrip().startswith("have"):
        if m and m.group(1) not in ("by",):
            return [m.group(1)]
        return ["this"]
    m = re.match(r"\s*obtain\s+(.*?)\s*(?::(?!=)|:=)", text, re.S)
    if m:
        return [n for n in re.findall(IDENT, m.group(1)) if n not in ("rfl", "_")]
    return []


def word_sub(text, name, rep):
    return re.sub(r"(?<![\w'.])" + re.escape(name) + r"(?![\w'])", rep, text)


def plan(src, n, decl_text):
    """The edit for nested step n: (cut range, insert position, insert text, scope range, scope
    replacement function) or a reason it cannot move."""
    b = src
    start, stop = n["start"], n["stop"]
    span = line_span(b, start, stop)
    if span is None:
        return None, "shares its lines with other text"
    if n["kind"] not in ("have", "obtain"):
        return None, f"kind {n['kind']}"
    top = n["topStart"]
    tspan = line_span(b, top, top) or (b.rfind(b"\n", 0, top) + 1, None)
    ins = b.rfind(b"\n", 0, top) + 1
    text = (b" " * indent_of(b, start) + b[start:stop]).decode() + "\n"
    col, tcol = indent_of(b, start), indent_of(b, top)
    names = bound_names(b[start:stop].decode())
    extra = n["topExtra"]
    if n["class"] == "lift" or len(extra) > 8:
        return None, "lift (too many extra variables)"
    if any(e["isLet"] for e in extra):
        return None, "uses a `let` variable"
    if any("⋯" in e["type"] for e in extra):
        return None, "an extra variable's type does not print"
    scope = (span[1], n["outerStop"])
    scope_text = b[scope[0]:scope[1]].decode()
    renames = {}
    for nm in names:
        others = len(re.findall(r"(?<![\w'.])" + re.escape(nm) + r"(?![\w'])", decl_text))
        inside = len(re.findall(r"(?<![\w'.])" + re.escape(nm) + r"(?![\w'])", text + scope_text))
        if others > inside:  # bound or used elsewhere in the declaration
            k = 1
            while re.search(r"(?<![\w'.])" + re.escape(f"{nm}_h{k}") + r"(?![\w'])", decl_text):
                k += 1
            renames[nm] = f"{nm}_h{k}"
    head = text
    for nm, new in renames.items():
        head = word_sub(head, nm, new) if nm != "this" else head
        scope_text = word_sub(scope_text, nm, new) if nm != "this" else scope_text
    if "this" in renames:
        return None, "anonymous `have` would be shadowed"
    if extra:
        if n["kind"] != "have" or len(names) != 1:
            return None, "∀-hoist of an obtain"
        nm = renames.get(names[0], names[0])
        args = " ".join(e["name"] for e in extra)
        if re.search(r"\bat\b[^\n]*(?<![\w'.])" + re.escape(nm) + r"(?![\w'])", scope_text):
            return None, "used as an `at` target in its scope"
        body = b[start:stop].decode()
        for o, nw in renames.items():
            body = word_sub(body, o, nw)
        m = re.match(r"(\s*have\s+" + re.escape(nm) + r"\s*:)(.*?)(:=)(.*)$", body, re.S)
        if not m:
            return None, "cannot parse the `have`"
        ty, proof = m.group(2).strip(), m.group(4)
        binders = " ".join(f"({e['name']} : {e['type']})" for e in extra)
        ind = " " * (tcol + 2)
        p = proof.strip()
        if p.startswith("by"):
            tacs = p[2:]
            lines = tacs.split("\n")
            first = lines[0].strip()
            rest = "\n".join(lines[1:])
            base = min((len(l) - len(l.lstrip(" ")) for l in lines[1:] if l.strip()), default=0)
            body_lines = ([ind + first] if first else []) + [
                ind + l[base:] if l.strip() else l for l in lines[1:]]
            pbody = "\n".join(body_lines)
        else:
            pbody = ind + "exact " + reindent(p, indent_of(b, start) + 4, tcol + 4)
        head = (" " * tcol + f"have {nm} : ∀ {binders}, {ty} := by\n" + ind + f"intro {args}\n"
                + pbody.rstrip("\n") + "\n")
        scope_text = word_sub(scope_text, nm, f"({nm} {args})")
        # the extra variables must keep their names up to the use sites: checked by Lean
    else:
        head = reindent(head, col, tcol)
    return dict(cut=span, ins=ins, head=head, scope=scope, scope_text=scope_text,
                renames=renames, forall=bool(extra)), None


OPS = ["=", "≤", "<", "≠", "≥", ">", "∣", "↔", "⊆", "⊂", "∈", "→", "≃", "≅", "≡"]


def top_level_op(t):
    """Split a relation `a op b` at its first top-level operator (spaces around it)."""
    depth = 0
    i = 0
    while i < len(t):
        ch = t[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0 and ch == " ":
            for op in OPS:
                if t.startswith(" " + op + " ", i):
                    return t[:i].strip(), op, t[i + len(op) + 2:].strip()
        i += 1
    return None


def fmt_have(name, ty, proof, tcol):
    """`have name : ty := proof` at column tcol; the proof's later lines keep their relative
    indentation, two columns in."""
    lines = proof.strip("\n").split("\n")
    first = lines[0].strip()
    rest = [l for l in lines[1:]]
    base = min((len(l) - len(l.lstrip(" ")) for l in rest if l.strip()), default=0)
    out = " " * tcol + f"have {name} : {ty} := {first}\n"
    for l in rest:
        out += (" " * (tcol + 2) + l[base:] if l.strip() else "") + "\n"
    return out


def plan_calc(src, steps, outer_start, outer_stop, decl_text, tcol):
    """Turn `have h : T := by calc s₁ := p₁ … sₙ := pₙ` (a main-chain step) into the steps
    `have h_1 : s₁ := p₁ … have h_n : sₙ := pₙ` and `have h : T := by exact Trans.trans h_1 (…)`."""
    b = src
    head = b[outer_start:steps[0]["start"]].decode()
    m = re.match(r"(\s*have\s+(" + IDENT + r")\s*:.*?):=\s*(by\s+)?calc\s*$", head, re.S)
    if not m:
        return None, "the step's proof is not just a `calc`"
    if b[steps[-1]["stop"]:outer_stop].strip():
        return None, "text after the `calc`"
    if any(st["topExtra"] for st in steps):
        return None, "a `calc` step uses variables of the step's proof"
    name = m.group(2)
    names, out, prev_rhs = [], "", None
    for i, st in enumerate(steps):
        t = b[st["start"]:st["stop"]].decode()
        k = t.find(":=")
        if k < 0:
            return None, "a `calc` step without `:=`"
        rel, proof = t[:k].strip(), t[k + 2:]
        if rel.startswith("_"):
            mm = re.match(r"_\s*(\S+)\s*(.*)$", rel, re.S)
            if not mm or prev_rhs is None:
                return None, "cannot read a `calc` step"
            op, rhs = mm.group(1), mm.group(2).strip()
            ty = f"{prev_rhs} {op} {rhs}"
        else:
            sp = top_level_op(rel)
            if not sp:
                return None, "cannot split the first `calc` relation"
            ty, rhs = rel, sp[2]
        prev_rhs = rhs if not rhs.startswith("(") or True else rhs
        j = 1
        while re.search(r"(?<![\w'.])" + re.escape(f"{name}_{i+1}" + ("" if j == 1 else f"_{j}")) + r"(?![\w'])", decl_text):
            j += 1
        nm = f"{name}_{i+1}" + ("" if j == 1 else f"_{j}")
        names.append(nm)
        out += fmt_have(nm, ty, proof, tcol)
    chain = names[-1]
    for nm in reversed(names[:-1]):
        chain = f"Trans.trans {nm} ({chain})" if " " in chain else f"Trans.trans {nm} {chain}"
    ls = b.rfind(b"\n", 0, outer_start) + 1
    le = b.find(b"\n", outer_stop)
    le = len(b) if le < 0 else le + 1
    if b[ls:outer_start].strip():
        return None, "the step shares its first line"
    hdr = " ".join(m.group(1).split())
    out += " " * tcol + f"{hdr} := by\n" + " " * (tcol + 2) + f"exact {chain}\n"
    return dict(span=(ls, le), text=out, names=names), None


def apply(src, e):
    b = src
    (c0, c1), (s0, s1), ins = e["cut"], e["scope"], e["ins"]
    assert ins <= c0 <= c1 <= s0 <= s1
    return (b[:ins] + e["head"].encode() + b[ins:c0] + b[c1:s0] + e["scope_text"].encode() + b[s1:])


def run_passes(mod, wp, passes):
    """The hoisting passes on the working copy wp; returns the log of moves."""
    log = []
    failed = set()
    for p in range(passes):
        moved = 0
        d = census(mod, ROOT)
        nested = sorted(d["nestedList"], key=lambda n: n["start"])

        def decl_text_of(src, pos, top_stop):
            dstart = max(src.rfind(b"\ntheorem ", 0, pos), src.rfind(b"\nlemma ", 0, pos), 0)
            nxt = [src.find(k, top_stop) for k in (b"\ntheorem ", b"\nlemma ", b"\ndef ", b"\nend ")]
            nxt = [x for x in nxt if x >= 0]
            return src[dstart:min(nxt) if nxt else len(src)].decode()

        # calc blocks that are the whole proof of a main-chain step
        calcs = {}
        for n in nested:
            if n["kind"] == "calc" and n["outerStart"] == n["topStart"]:
                calcs.setdefault(n["outerStart"], []).append(n)
        # nested have/obtain steps not inside another nested step (those move with it)
        maximal = [n for n in nested if n["kind"] in ("have", "obtain") and not any(
            o is not n and o["start"] <= n["start"] and n["stop"] <= o["stop"] and
            o["kind"] in ("have", "obtain") and (o["start"], o["stop"]) != (n["start"], n["stop"])
            for o in nested)]
        # at most one edit per main-chain step per pass, applied from the end of the file, so
        # the byte offsets of the edits still to come stay valid
        todo, seen_top = [], set()
        for top, steps in calcs.items():
            # a calc can move only once nothing is nested inside its steps
            if any(o["kind"] in ("have", "obtain") and o["topStart"] == top for o in nested):
                continue
            todo.append(("calc", top, steps))
            seen_top.add(top)
        for n in sorted(maximal, key=lambda n: -n["start"]):
            if n["topStart"] in seen_top:
                continue
            seen_top.add(n["topStart"])
            todo.append(("step", n["topStart"], n))
        src = open(wp, "rb").read()
        edits = []
        for kind, top, item in sorted(todo, key=lambda t: -t[1]):
            if kind == "calc":
                steps = sorted(item, key=lambda n: n["start"])
                n0 = steps[0]
                rec = dict(decl=n0["decl"], line=n0["line"], kind="calc block", cls="hoist", pass_=p + 1)
                e, why = plan_calc(src, steps, n0["outerStart"], n0["outerStop"],
                                   decl_text_of(src, top, n0["topStop"]), indent_of(src, top))
                if e is None:
                    rec["result"] = f"skipped: {why}"
                    log.append(rec)
                    continue
                key = src[e["span"][0]:e["span"][1]]
                ed = dict(start=e["span"][0], end=e["span"][1], text=e["text"].encode(), rec=rec, e=e, kind=kind, key=key)
            else:
                n = item
                rec = dict(decl=n["decl"], line=n["line"], kind=n["kind"], cls=n["class"], pass_=p + 1)
                e, why = plan(src, n, decl_text_of(src, n["start"], n["topStop"]))
                if e is None:
                    rec["result"] = f"skipped: {why}"
                    log.append(rec)
                    continue
                (c0, c1), (s0, s1), ins = e["cut"], e["scope"], e["ins"]
                key = src[n["start"]:n["stop"]]
                ed = dict(start=ins, end=s1, text=e["head"].encode() + src[ins:c0] + src[c1:s0] + e["scope_text"].encode(),
                          rec=rec, e=e, kind=kind, key=key)
            if ed["key"] in failed:
                continue
            edits.append(ed)
        kept = batch.apply_batch(mod, wp, edits)
        kept_ids = {id(x) for x in kept}
        for ed in edits:
            rec, e = ed["rec"], ed["e"]
            if id(ed) in kept_ids:
                if ed["kind"] == "calc":
                    rec["result"] = f"calc turned into {len(e['names'])} steps"
                else:
                    rec["result"] = "moved" + (" under ∀" if e["forall"] else "") + (
                        f", renamed {e['renames']}" if e["renames"] else "")
                moved += 1
            else:
                failed.add(ed["key"])
                rec["result"] = "reverted"
            log.append(rec)
            print(f"pass {p+1} line {rec['line']} ({rec['kind']}, {rec['cls']}): {rec['result']}", flush=True)
        if moved == 0:
            break
    return log


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mod")
    ap.add_argument("--passes", type=int, default=40)
    a = ap.parse_args()
    mod = a.mod
    orig = work.orig_path(mod)
    wp = os.path.join(ROOT, work.rel(mod))
    os.makedirs(os.path.dirname(wp), exist_ok=True)
    shutil.copy(orig, wp)
    log = run_passes(mod, wp, a.passes)
    final = census(mod, ROOT)
    # statements unchanged (C1's check)
    rc0, e0, O, _ = work.extract(mod, None, "/tmp/e1-hoist-orig")
    rc1, e1, P, _ = work.extract(mod, ROOT, "/tmp/e1-hoist-new")
    on = {r["name"]: r["type"] for r in O}
    pn = {r["name"]: r["type"] for r in P}
    changed = [n for n in on if pn.get(n) != on[n]]
    os.makedirs(OUT, exist_ok=True)
    res = dict(module=mod, elabErrors=e1, statementsChanged=changed,
               nestedBefore=None, nestedAfter=final["nested"],
               hformAfter=final["hform"], tacticTheorems=final["tacticTheorems"], moves=log)
    json.dump(res, open(f"{OUT}/{mod}.json", "w"), indent=1, ensure_ascii=False)
    os.makedirs("scripts/e1/edits", exist_ok=True)
    a_ = open(orig, encoding="utf-8").read().splitlines(keepends=True)
    b_ = open(wp, encoding="utf-8").read().splitlines(keepends=True)
    open(f"scripts/e1/edits/{mod}.hoist.patch", "w").writelines(
        difflib.unified_diff(a_, b_, fromfile=f"a/{work.rel(mod)}", tofile=f"b/{work.rel(mod)}"))
    print(json.dumps({k: v for k, v in res.items() if k != "moves"}, ensure_ascii=False))


if __name__ == "__main__":
    main()
