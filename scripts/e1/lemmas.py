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
import batch  # noqa: E402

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


def inst_edits(src, inst, name):
    """Candidate edits (start, end, text) rewriting one instance to use lemma `name`: with the
    lemma alone, then with the instance's old lemma list added."""
    a, b = inst["start"], inst["stop"]
    la, lb = lines_of(src, a, b)
    col = a - la
    local = set(re.findall(r"have\s+(" + IDENT + r")", src.decode())) | set(
        re.findall(r"\((" + IDENT + r")\s*:", src.decode()))
    olds = lambda t_: [x for x in old_lemmas(t_) if x not in local]
    out = []
    if inst["kind"] == "have":
        t = src[a:b].decode()
        k = t.find(":=")
        if k < 0:
            return []
        old = olds(t[k:])
        for c in [f"grind [{name}]"] + ([f"grind [{', '.join([name] + old)}]"] if old else []) + [f"simp [{name}]"]:
            out.append((a, b, (t[:k] + ":= by " + c).encode()))
    else:
        sts = steps_in(src, la, lb)
        if not sts:
            return []
        last = step_name(sts[-1][3]) or "this"
        removed = [x[2] for x in sts[:-1] if x[2] != last]
        old = sorted({l for x in sts for l in olds(x[3].split(":=", 1)[-1])})
        for call in [f"grind [{name}]"] + ([f"grind [{', '.join([name] + old)}]"] if old else []):
            body = chain_edit(src, la, lb, col, last, inst["type"], call, removed)
            suf = 0
            while suf < min(len(src), len(body)) - la and src[len(src) - 1 - suf] == body[len(body) - 1 - suf]:
                suf += 1
            out.append((la, len(src) - suf, body[la:len(body) - suf]))
    return out


def extract_round(mod, wp, clusters, n0, log):
    """Extract a set of clusters with disjoint instances in one go. Returns the number kept."""
    src0 = open(wp, "rb").read()
    plans_, n = [], n0
    for cl in clusters:
        insts = [i for i in sorted(cl["instances"], key=lambda i: i["start"])
                 if i["kind"] == "have" or i["kind"].startswith("chain")]
        if len(insts) < 2:
            continue
        name = f"e1_{n}"
        n += 1
        decls = sorted({i["decl"] for i in cl["instances"]})
        ins = decl_start(src0, insts[0]["start"])
        call = variants(cl["call"])[0]
        text = (f"/-- Extracted by E1 (shared by {', '.join(decls)}). -/\n"
                f"lemma {name} : {cl['statementWide']} := by\n  intros\n  {call}\n\n").encode()
        cands = [inst_edits(src0, i, name) for i in insts]
        plans_.append(dict(cl=cl, name=name, ins=ins, text=text, insts=insts, cands=cands, choice=[0] * len(insts)))
    if not plans_:
        return 0

    def edits_for(pl_list):
        es = []
        for pi, pl in enumerate(pl_list):
            es.append(dict(start=pl["ins"], end=pl["ins"], text=pl["text"], tag=(pi, -1)))
            for ii, cs in enumerate(pl["cands"]):
                if pl["choice"][ii] is not None and pl["choice"][ii] < len(cs):
                    a, b, t = cs[pl["choice"][ii]]
                    es.append(dict(start=a, end=b, text=t, tag=(pi, ii)))
        return es

    def run(pl_list):
        open(wp, "wb").write(src0)
        kept = batch.apply_batch(mod, wp, edits_for(pl_list))
        return {e["tag"] for e in kept}

    tags = run(plans_)
    # second variant for the instances that failed, once
    retry = False
    for pi, pl in enumerate(plans_):
        for ii in range(len(pl["insts"])):
            if (pi, ii) not in tags and (pi, -1) in tags:
                pl["choice"][ii] += 1
                retry = True
            elif (pi, ii) not in tags:
                pl["choice"][ii] = None
    if retry:
        tags = run(plans_)
    # keep lemmas used at least twice
    final = []
    for pi, pl in enumerate(plans_):
        uses = sum((pi, ii) in tags for ii in range(len(pl["insts"])))
        rec = dict(lemma=pl["name"], statement=pl["cl"]["statementWide"], route=pl["cl"]["route"],
                   call=pl["cl"]["call"], instances=[(i["decl"], i["kind"], i["line"]) for i in pl["insts"]],
                   uses=uses)
        if (pi, -1) not in tags:
            rec["result"] = "lemma does not compile"
        elif uses < 2:
            rec["result"] = f"reverted: used {uses} time(s)"
        else:
            rec["result"] = f"kept, used {uses} times"
            for ii in range(len(pl["insts"])):
                if (pi, ii) not in tags:
                    pl["choice"][ii] = None
            final.append(pl)
        log.append(rec)
        print(f"{pl['name']}: {rec['result']}  [{rec['statement'][:100]}]", flush=True)
    if len(final) < len(plans_):
        if final:
            run(final)
        else:
            open(wp, "wb").write(src0)
    # rename to consecutive numbers is unnecessary: names are unique per run
    return len(final)


def prune_all(mod, wp, rounds=12):
    """Drop, one per call per round, the extra lemmas of `grind [e1_N, l₁, …]` calls."""
    needed = set()
    for _ in range(rounds):
        cur = open(wp, "rb").read().decode()
        edits = []
        for m in re.finditer(r"grind \[(e1_\d+), ([^\]]*)\]", cur):
            ls = [x.strip() for x in m.group(2).split(",")]
            cand = [x for x in ls if (m.start(), x) not in needed and (m.group(1), x) not in needed]
            if not cand:
                continue
            x = cand[0]
            rest = [y for y in ls if y != x]
            txt = f"grind [{', '.join([m.group(1)] + rest)}]"
            bs = len(cur[:m.start()].encode())
            edits.append(dict(start=bs, end=bs + len(m.group(0).encode()), text=txt.encode(), key=(m.group(1), x)))
        if not edits:
            return
        kept = {id(e) for e in batch.apply_batch(mod, wp, edits)}
        for e in edits:
            if id(e) not in kept:
                needed.add(e["key"])


SHALLOW = re.compile(r":=\s*(by\s+(grind|simp|omega|simp_all|norm_num|trivial|assumption)\s*$|by\s+exact\s+" + IDENT +
                     r"\s*$|" + IDENT + r"\s*$)", re.S)


def inline_shallow(mod, wp, log, failed=None):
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
            if SHALLOW.search(" ".join(txt.split())) and (failed is None or txt.strip() not in failed):
                cands.append((s0, s1, nm, txt.strip()))
    deleted = 0
    edits = [dict(start=s0, end=s1, text=b"", nm=nm, txt=txt) for s0, s1, nm, txt in cands]
    kept = {id(e) for e in batch.apply_batch(mod, wp, edits)}
    for e in edits:
        ok = id(e) in kept
        if not ok and failed is not None:
            failed.add(e["txt"])
        if ok:
            log.append(dict(step=e["nm"], text=e["txt"][:120], result="inlined"))
        deleted += ok
    return deleted


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mod")
    ap.add_argument("--max-lemmas", type=int, default=30)
    ap.add_argument("--summary", action="store_true", help="only check and report the working copy")
    ap.add_argument("--again", action="store_true",
                    help="second pass on the current working copy: keep the earlier lemma log, number on")
    a = ap.parse_args()
    mod = a.mod
    wp = os.path.join(ROOT, work.rel(mod))
    before = open(wp, encoding="utf-8").read()
    log, tried, n = [], set(), 1
    ilog0 = []
    prev = f"{OUT}/{mod}.json"
    if (a.again or a.summary) and os.path.exists(prev):
        P0 = json.load(open(prev))
        log = [dict(x, round=x.get("round", 1)) for x in P0["lemmas"]]
        ilog0 = P0.get("inlined", [])
        tried |= {x["statement"] for x in log}
    n = 1 + max([int(x) for x in re.findall(r"\blemma e1_(\d+)", before)] or [0])
    for _ in range(0 if a.summary else 3):
        d = census(mod)
        # a cluster that holds an extracted lemma itself would extract it again
        cls = [c for c in d["clusterList"] if c["route"] != "none" and c["covered"] and not c["shallow"]
               and c.get("call") and c["statementWide"] not in tried
               and not any(re.search(r"(^|\.)e1_\d+$", i["decl"]) for i in c["instances"])]
        if not cls:
            break
        # chains first (they cover more steps), then most instances; instances disjoint
        cls.sort(key=lambda c: (-max(int(i["kind"][5:]) if i["kind"].startswith("chain") else 1
                                     for i in c["instances"]), -len(c["instances"])))
        chosen, used = [], []
        for c in cls:
            rs = [(i["start"], i["stop"]) for i in c["instances"]]
            if any(a_ < y and x < b_ for a_, b_ in rs for x, y in used):
                continue
            chosen.append(c)
            used += rs
            tried.add(c["statementWide"])
            if len(chosen) >= a.max_lemmas:
                break
        k = extract_round(mod, wp, chosen, n, log)
        n += len(chosen)
        if k == 0:
            break
    if not a.summary:
        prune_all(mod, wp)
    ilog = list(ilog0)
    failed = set()
    for _ in range(0 if a.summary else 4):
        if inline_shallow(mod, wp, ilog, failed) == 0:
            break
    rc0, e0, O, _ = work.extract(mod, None, "/tmp/e1-lemmas-orig")
    rc1, e1, P, _ = work.extract(mod, ROOT, "/tmp/e1-lemmas-new")
    # binder names made by macro hygiene carry a hash of their position; drop it
    hyg = lambda t: re.sub(r"\._@\.[^\s:()]*?\._hyg\.\d+", "", t)
    on = {r["name"]: hyg(r["type"]) for r in O}
    pn = {r["name"]: hyg(r["type"]) for r in P}
    changed = [x for x in on if pn.get(x) != on[x]]
    final = hoist.census(mod, ROOT)
    os.makedirs(OUT, exist_ok=True)
    res = dict(module=mod, elabErrors=e1, statementsChanged=changed, nestedAfter=final["nested"],
               hformAfter=final["hform"], tacticTheorems=final["tacticTheorems"],
               hformList=final["hformList"], lemmas=log, inlined=ilog)
    json.dump(res, open(f"{OUT}/{mod}.json", "w"), indent=1, ensure_ascii=False)
    after = open(wp, encoding="utf-8").read()
    open(f"scripts/e1/edits/{mod}.lemmas{'2' if a.again else ''}.patch", "w").writelines(difflib.unified_diff(
        before.splitlines(keepends=True), after.splitlines(keepends=True),
        fromfile=f"a/{work.rel(mod)}", tofile=f"b/{work.rel(mod)}"))
    print(json.dumps({k: v for k, v in res.items() if k not in ("lemmas", "inlined", "hformList")}, ensure_ascii=False))
    for h in final["hformList"]:
        print(h)


if __name__ == "__main__":
    main()
