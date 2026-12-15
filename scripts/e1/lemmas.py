#!/usr/bin/env python3
"""E1 Stage B, piece 3: shared lemmas (SPEC §8, E1).

Works on the working copy left by piece 2 (.lake/e1/src/PATH.lean). Two parts:

1. **Shared lemmas.** The census (`paclib census --calls`) anti-unifies the file's steps,
   theorem statements and chains of consecutive `=` steps, and proves each generalization by
   route (a) or (b), with a one-call proof (`intros; grind [L]` or `simp [L]`, pruned lemma
   list). For each generalization that is covered by its instances and not shallow (a lemma-free
   `grind`/`simp` does not prove it), most instances first:
   * the lemma `lemma e1_N : S := by intros; <call>` goes before the first declaration that has an
     instance;
   * each instance is rewritten to use it: a step's proof becomes `by grind [e1_N]` (or `simp`);
     a chain of steps becomes one step `have h : a = c := by grind [e1_N]`, and later steps that
     named a removed step get `by grind`;
   * each rewrite is kept only if the file compiles; the lemma is kept only if at least two
     instances use it (SPEC: used at least twice). The census is rerun after each lemma.
2. **Inline shallow steps.** A main-chain step closed by one lemma-free call (`grind`, `simp`,
   `omega`, or just a hypothesis) is deleted when the file still compiles without it.

Finally the statements are compared with the original (C1's check) and the census reports H-form.

usage: lemmas.py MODULE
Writes data/e1/lemmas/MODULE.json and scripts/e1/edits/MODULE.lemmas.patch.
"""
import argparse, difflib, json, os, re, subprocess, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, HERE)
import work  # noqa: E402
import hoist  # noqa: E402

ROOT = hoist.ROOT
OUT = "data/e1/lemmas"
IDENT = hoist.IDENT
DECL = re.compile(rb"\n(theorem|lemma|def|example|instance|abbrev|noncomputable def) ")


def census(mod):
    env = dict(os.environ, PACLIB_SOURCE_ROOT=ROOT)
    out = f"/tmp/e1-lemmas-{mod}.json"
    r = subprocess.run(["lake", "env", ".lake/build/bin/paclib", "census", "--calls", "--no-closure",
                        "--out", out] + work.lean_args(mod) + [mod], env=env, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"census failed:\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    return json.load(open(out))


def decl_start(src, pos):
    """Start of the top-level declaration containing pos, docstring included."""
    starts = [m.start() + 1 for m in DECL.finditer(src) if m.start() + 1 <= pos]
    a = max(starts, default=0)
    before = src[:a].rstrip()
    if before.endswith(b"-/"):
        d = before.rfind(b"/--")
        if d >= 0 and src[d:a].count(b"-/") == 1:
            a = d
    return a


def decl_end(src, pos):
    nxt = [m.start() + 1 for m in DECL.finditer(src) if m.start() + 1 > pos]
    return min(nxt, default=len(src))


def lines_of(src, a, b):
    ls = src.rfind(b"\n", 0, a) + 1
    le = src.find(b"\n", b)
    return ls, (len(src) if le < 0 else le + 1)


def step_name(text):
    m = re.match(r"\s*have\s+(" + IDENT + r")", text)
    return m.group(1) if m else None


def steps_in(src, a, b):
    """Main-chain-like steps (`have` lines) in [a, b): (start, end, name, text), end exclusive,
    extent = until the next line indented no deeper."""
    out = []
    text = src[a:b].decode()
    lines = text.split("\n")
    offs, o = [], a
    for l in lines:
        offs.append(o)
        o += len(l.encode()) + 1
    for i, l in enumerate(lines):
        m = re.match(r"(\s*)have\s+(" + IDENT + r")", l)
        if not m:
            continue
        ind = len(m.group(1))
        j = i + 1
        while j < len(lines) and (not lines[j].strip() or len(lines[j]) - len(lines[j].lstrip(" ")) > ind):
            j += 1
        end = offs[j] if j < len(lines) else b
        out.append((offs[i], end, m.group(2), src[offs[i]:end].decode()))
    return out


def variants(call):
    short = call.replace("_root_.", "")
    return [short, call] if short != call else [call]


def old_lemmas(proof):
    """Lemma names in the `[…]` lists of a one-call proof."""
    out = []
    for lst in re.findall(r"\[([^\]]*)\]", proof):
        for x in lst.split(","):
            x = x.strip()
            if re.fullmatch(r"[\w.'₀-₉]+", x) and x not in out:
                out.append(x)
    return out


def chain_edit(cur, la, lb, col, last, ty, call, removed):
    """Replace the chain's steps (lines la..lb) by one step; later steps that named a removed step
    get `by grind`."""
    new = " " * col + f"have {last} : {ty} := by {call}\n"
    body = cur[:la] + new.encode() + cur[lb:]
    de = decl_end(body, la + len(new.encode()))
    pieces = []
    for s0, s1, nm, txt in steps_in(body, la + len(new.encode()), de):
        rhs = txt.split(":=", 1)[1] if ":=" in txt else ""
        if any(re.search(r"(?<![\w'.])" + re.escape(r) + r"(?![\w'])", rhs) for r in removed):
            pieces.append((s0, s1, txt.split(":=", 1)[0].rstrip() + " := by grind\n"))
    for s0, s1, rep in reversed(pieces):
        body = body[:s0] + rep.encode() + body[s1:]
    return body


def prune(mod, wp, name):
    """In the call `grind [name, l₁, …]` just written, drop each lᵢ the file compiles without."""
    cur = open(wp, "rb").read().decode()
    m = re.search(r"grind \[" + re.escape(name) + r", ([^\]]*)\]", cur)
    if not m:
        return
    keep = [x.strip() for x in m.group(1).split(",")]
    for x in list(keep):
        fewer = [y for y in keep if y != x]
        cur = open(wp, "rb").read().decode()
        m = re.search(r"grind \[" + re.escape(name) + r"(, [^\]]*)?\]", cur)
        new = cur[:m.start()] + f"grind [{', '.join([name] + fewer)}]" + cur[m.end():]
        if try_write(mod, wp, new.encode())[0]:
            keep = fewer


def try_write(mod, wp, new):
    old = open(wp, "rb").read()
    open(wp, "wb").write(new)
    ok, errs = hoist.compiles(mod, wp)
    if not ok:
        open(wp, "wb").write(old)
    return ok, (errs[0][-200:] if errs else "")


def extract(mod, wp, cl, n, log):
    """Try to extract cluster cl as lemma e1_n. True if kept."""
    src0 = open(wp, "rb").read()
    insts = sorted(cl["instances"], key=lambda i: i["start"])
    if any(i["kind"] in ("theorem",) or i["kind"].startswith("calc") for i in insts):
        insts = [i for i in insts if i["kind"] == "have" or i["kind"].startswith("chain")]
    if len(insts) < 2:
        return False
    name = f"e1_{n}"
    decls = sorted({i["decl"] for i in cl["instances"]})
    ins = decl_start(src0, insts[0]["start"])
    lemma_ok = None
    for call in variants(cl["call"]):
        text = (f"/-- Extracted by E1 (shared by {', '.join(decls)}). -/\n"
                f"lemma {name} : {cl['statementWide']} := by\n  intros\n  {call}\n\n")
        ok, err = try_write(mod, wp, src0[:ins] + text.encode() + src0[ins:])
        if ok:
            lemma_ok = text
            break
    rec = dict(lemma=name, statement=cl["statementWide"], route=cl["route"], call=cl["call"],
               instances=[(i["decl"], i["kind"], i["line"]) for i in insts], uses=[])
    if lemma_ok is None:
        rec["result"] = f"lemma does not compile: {err}"
        log.append(rec)
        return False
    delta = len(lemma_ok.encode())
    uses = 0
    for inst in sorted(insts, key=lambda i: -i["start"]):
        cur = open(wp, "rb").read()
        a, b = inst["start"] + delta, inst["stop"] + delta
        la, lb = lines_of(cur, a, b)
        col = a - la
        cands = []
        local = set(re.findall(r"have\s+(" + IDENT + r")", cur.decode())) | set(
            re.findall(r"\((" + IDENT + r")\s*:", cur.decode()))
        old_lemmas_ = lambda t_: [x for x in old_lemmas(t_) if x not in local]
        if inst["kind"] == "have":
            t = cur[a:b].decode()
            k = t.find(":=")
            if k < 0:
                continue
            old = old_lemmas_(t[k:])
            for c in (f"grind [{name}]", f"simp [{name}]") + ((f"grind [{', '.join([name] + old)}]",) if old else ()):
                cands.append(cur[:a] + (t[:k] + ":= by " + c).encode() + cur[b:])
        else:  # chain of steps
            sts = [s for s in steps_in(cur, la, lb)]
            if not sts:
                continue
            last = step_name(sts[-1][3]) or "this"
            removed = [s[2] for s in sts[:-1] if s[2] != last]
            old = sorted({l for s_ in sts for l in old_lemmas_(s_[3].split(":=", 1)[-1])})
            for call in [f"grind [{name}]"] + ([f"grind [{', '.join([name] + old)}]"] if old else []):
                cands.append(chain_edit(cur, la, lb, col, last, inst["type"], call, removed))
        kept = False
        for c in cands:
            ok, err = try_write(mod, wp, c)
            if ok:
                kept = True
                prune(mod, wp, name)
                break
        rec["uses"].append(dict(decl=inst["decl"], line=inst["line"], kind=inst["kind"], kept=kept,
                                error=None if kept else err))
        uses += kept
    if uses < 2:
        open(wp, "wb").write(src0)
        rec["result"] = f"reverted: used {uses} time(s)"
        log.append(rec)
        return False
    rec["result"] = f"kept, used {uses} times"
    log.append(rec)
    return True


SHALLOW = re.compile(r":=\s*(by\s+(grind|simp|omega|simp_all|norm_num|trivial|assumption)\s*$|by\s+exact\s+" + IDENT +
                     r"\s*$|" + IDENT + r"\s*$)", re.S)


def inline_shallow(mod, wp, log):
    """Delete main-chain steps closed by one lemma-free call when the file compiles without them."""
    src = open(wp, "rb").read()
    cands = []
    for m in DECL.finditer(src):
        a = m.start() + 1
        b = decl_end(src, a)
        for s0, s1, nm, txt in steps_in(src, a, b):
            if s0 - (src.rfind(b"\n", 0, s0) + 1) != 0:
                continue
            ind = len(txt) - len(txt.lstrip(" "))
            if ind != 2:
                continue
            if SHALLOW.search(" ".join(txt.split())):
                cands.append((s0, s1, nm, txt.strip()))
    deleted = 0
    for s0, s1, nm, txt in sorted(cands, key=lambda c: -c[0]):
        cur = open(wp, "rb").read()
        ok, err = try_write(mod, wp, cur[:s0] + cur[s1:])
        log.append(dict(step=nm, text=txt[:120], result="inlined" if ok else "kept"))
        deleted += ok
        print(f"inline {nm}: {'inlined' if ok else 'kept'}", flush=True)
    return deleted


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mod")
    ap.add_argument("--max-lemmas", type=int, default=30)
    a = ap.parse_args()
    mod = a.mod
    wp = os.path.join(ROOT, work.rel(mod))
    before = open(wp, encoding="utf-8").read()
    log, tried, n = [], set(), 1
    while n <= a.max_lemmas:
        d = census(mod)
        cls = [c for c in d["clusterList"] if c["route"] != "none" and c["covered"] and not c["shallow"]
               and c.get("call") and c["statementWide"] not in tried]
        if not cls:
            break
        # chains first (they cover more steps), then most instances
        cls.sort(key=lambda c: (-max(int(i["kind"][5:]) if i["kind"].startswith("chain") else 1
                                     for i in c["instances"]), -len(c["instances"])))
        cl = cls[0]
        tried.add(cl["statementWide"])
        kept = extract(mod, wp, cl, n, log)
        print(f"lemma e1_{n}: {log[-1]['result']}  [{cl['statementWide'][:100]}]", flush=True)
        if kept:
            n += 1
    ilog = []
    inline_shallow(mod, wp, ilog)
    rc0, e0, O, _ = work.extract(mod, None, "/tmp/e1-lemmas-orig")
    rc1, e1, P, _ = work.extract(mod, ROOT, "/tmp/e1-lemmas-new")
    on = {r["name"]: r["type"] for r in O}
    pn = {r["name"]: r["type"] for r in P}
    changed = [x for x in on if pn.get(x) != on[x]]
    final = hoist.census(mod, ROOT)
    os.makedirs(OUT, exist_ok=True)
    res = dict(module=mod, elabErrors=e1, statementsChanged=changed, nestedAfter=final["nested"],
               hformAfter=final["hform"], tacticTheorems=final["tacticTheorems"],
               hformList=final["hformList"], lemmas=log, inlined=ilog)
    json.dump(res, open(f"{OUT}/{mod}.json", "w"), indent=1, ensure_ascii=False)
    after = open(wp, encoding="utf-8").read()
    open(f"scripts/e1/edits/{mod}.lemmas.patch", "w").writelines(difflib.unified_diff(
        before.splitlines(keepends=True), after.splitlines(keepends=True),
        fromfile=f"a/{work.rel(mod)}", tofile=f"b/{work.rel(mod)}"))
    print(json.dumps({k: v for k, v in res.items() if k not in ("lemmas", "inlined", "hformList")}, ensure_ascii=False))
    for h in final["hformList"]:
        print(h)


if __name__ == "__main__":
    main()
