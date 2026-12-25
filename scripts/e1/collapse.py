#!/usr/bin/env python3
"""E1 Stage B, piece 2: one call per step (SPEC §8, E1).

Works on the working copy left by piece 1 (.lake/e1/src/PATH.lean, see hoist.py). Each pass runs
the planner (`paclib cuts`, Paclib/Tactic/Collapse.lean) and applies its plans as text edits, from the end
of the file backwards, each kept only if the file still elaborates without errors:

* **collapse:** a step's proof (or a theorem's tail after its last step) becomes the one call
  that closes it, `grind [L]` or `simp [L]` with a pruned lemma list;
* **cut:** the goals left after the first k tactics of a step's proof (or tail) become new
  main-chain steps `have s : ∀ xs, G := by intro xs; <the rest>`, and the step's proof becomes
  one call that closes it from them;
* **hypothesis rewrite:** a main-chain `rw … at h` (`simp … at h`, …) becomes the step
  `have h : T' := by rwa … at h` (or `… ; exact h`).

Passes repeat until nothing changes. Then the statements are compared with the original (C1's
check) and the census reports H-form.

usage: collapse.py MODULE [--passes N] [--snapshot FILE]
Writes data/e1/collapse/MODULE.json and scripts/e1/edits/MODULE.collapse.patch (against the
piece-1 output).
"""
import argparse, difflib, json, os, re, shutil, subprocess, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, HERE)
import work  # noqa: E402
import hoist  # noqa: E402
import batch  # noqa: E402

ROOT = hoist.ROOT
OUT = "data/e1/collapse"
IDENT = hoist.IDENT


def plans(mod, skip=()):
    env = dict(os.environ, PACLIB_SOURCE_ROOT=ROOT)
    out = f"/tmp/e1-cuts-{mod}.json"
    sk = f"/tmp/e1-cuts-{mod}.skip.json"
    json.dump(sorted(skip), open(sk, "w"))
    r = subprocess.run(["lake", "env", ".lake/build/bin/paclib", "cuts", "--skip", sk, "--out", out]
                       + work.lean_args(mod) + [mod], env=env, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"cuts failed:\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    return json.load(open(out))


def decl_text(src, pos):
    starts = [m.start() for m in re.finditer(rb"\n(theorem|lemma|def|example|instance) ", src)]
    a = max([s for s in starts if s < pos], default=0)
    b = min([s for s in starts if s > pos], default=len(src))
    return src[a:b].decode()


def fresh(base, dtext, taken):
    i = 1
    while True:
        nm = f"{base}_{i}"
        if nm not in taken and not re.search(r"(?<![\w'.])" + re.escape(nm) + r"(?![\w'])", dtext):
            taken.add(nm)
            return nm
        i += 1


def ccol(src, pos):
    """Column of byte offset pos, in characters (`·` is two bytes)."""
    ls = src.rfind(b"\n", 0, pos) + 1
    return len(src[ls:pos].decode())


def body_text(src, rng, col):
    a, b = rng
    t = src[a:b].decode()
    old = ccol(src, a)
    lines = t.split("\n")
    out = [" " * col + lines[0].strip()]
    if len(lines) > 1:
        out.append(hoist.reindent("\n".join(lines[1:]), old, col))
    return "\n".join(out)


def have_text(src, name, h, col):
    """`have name : T := by` + intros + body, first line unindented (inserted at a column)."""
    s = f"have {name} : {h['type']} := by\n"
    if h["intros"]:
        s += " " * (col + 2) + "intro " + " ".join(h["intros"]) + "\n"
    s += body_text(src, h["body"], col + 2)
    return s


def sub_names(text, names):
    for j, nm in enumerate(names):
        text = re.sub(rf"\bS{j+1}\b", nm, text)
    return text


def variants(call):
    """The call with `_root_.` stripped first, then as the planner proved it."""
    short = call.replace("_root_.", "")
    return [short, call] if short != call else [call]


def unwrap(t):
    """Drop parentheses that wrap the whole term."""
    while t.startswith("(") and t.endswith(")"):
        depth = 0
        for i, ch in enumerate(t):
            depth += ch == "("
            depth -= ch == ")"
            if depth == 0 and i < len(t) - 1:
                return t
        t = t[1:-1].strip()
    return t


def at_have(src, a, newname, col):
    """`have newname : T' := by rwa … at h` for a tactic that rewrites hypothesis h."""
    r0, r1 = a["range"]
    t = src[r0:r1].decode().strip()
    nm = a["name"]
    m = re.fullmatch(r"rw\s*(\[.*\])\s+at\s+" + re.escape(nm), t, re.S)
    m2 = re.fullmatch(r"simp(\s+only)?\s*(\[.*\])?\s+at\s+" + re.escape(nm), t, re.S)
    if m:
        proof = f"by rwa {m.group(1)} at {nm}"
    elif m2:
        proof = f"by simpa{m2.group(1) or ''}{' ' + m2.group(2) if m2.group(2) else ''} using {nm}"
    else:
        proof = "by\n" + " " * (col + 2) + t + "\n" + " " * (col + 2) + f"exact {nm}"
    return f"have {newname} : {a['type']} := {proof}"


def edits_of(src, d):
    """Candidate edits: (start, end, kind, line, decl, [replacement variants], info)."""
    out = []
    for b in d["blocks"]:
        p = b["plan"]
        if not p:
            continue
        r0, r1 = b["replace"]
        ins = b["start"]
        col = ccol(src, ins)
        dt = decl_text(src, ins)
        bn = hoist.bound_names(src[ins:r1].decode())
        base = bn[0] if bn and bn[0] != "this" else "s"
        if "termCut" in p:
            taken = set()
            haves, proof = [], src[r0:r1].decode()
            args = sorted(p["termCut"], key=lambda x: -x["range"][0])
            for arg in args:
                nm = fresh(base, dt, taken)
                txt = unwrap(" ".join(arg["text"].split()))
                hv = f"have {nm} : {arg['type']} := {txt}"
                haves.insert(0, hv)
                x0, x1 = arg["range"][0] - r0, arg["range"][1] - r0
                pb = proof.encode()
                proof = (pb[:x0] + nm.encode() + pb[x1:]).decode()
            X = ("\n" + " " * col).join(haves) + "\n" + " " * col + src[ins:r0].decode() + proof
            out.append((ins, r1, f"term cut ({len(haves)} new)", b["line"], b["decl"], [X.encode()],
                        ", ".join(a_["type"][:40] for a_ in args)))
            continue
        if "atFirst" in p:
            af = p["atFirst"]
            a0, a1 = af["range"]
            nxt = a1
            while nxt < r1 and src[nxt:nxt + 1] in (b" ", b"\n", b";"):
                nxt += 1
            if nxt >= r1:
                continue
            nm = fresh(af["name"], dt, set())
            X = (at_have(src, af, nm, col) + "\n" + " " * col).encode() + src[ins:a0] + \
                hoist.word_sub(src[nxt:r1].decode(), af["name"], nm).encode()
            out.append((ins, r1, "hypothesis rewrite in a step", b["line"], b["decl"], [X],
                        src[a0:a1].decode()))
            continue
        if "collapse" in p:
            vs = [(("by " + c) if b["kind"] == "step" else c).encode() for c in variants(p["collapse"])]
            out.append((r0, r1, "collapse " + b["kind"], b["line"], b["decl"], vs, p["collapse"]))
        else:
            cut = p["cut"]
            if b["kind"] != "step":
                base = "s"
            taken = set()
            names = [fresh(base, dt, taken) for _ in cut["haves"]]
            haves = ("\n" + " " * col).join(have_text(src, nm, h, col) for nm, h in zip(names, cut["haves"]))
            vs = []
            closes = variants(sub_names(cut["close"], names))
            m_ = re.fullmatch(r"rwa\s*(\[.*\])", cut["close"].strip(), re.S)
            if m_ and len(names) == 1:
                # the printed step may differ from the rewritten goal up to instances: simpa
                # closes it where `rwa`'s `assumption` does not
                closes += [f"simpa only {m_.group(1)} using {names[0]}", f"simpa {m_.group(1)} using {names[0]}"]
            for c in closes:
                if b["kind"] == "step":
                    vs.append(haves.encode() + b"\n" + (" " * col).encode() + src[ins:r0] + ("by " + c).encode())
                else:
                    vs.append(haves.encode() + b"\n" + (" " * col + c).encode())
            out.append((ins, r1, f"cut {b['kind']} ({len(names)} new, {cut['shape']}, k={cut['k']})",
                        b["line"], b["decl"], vs, f"{', '.join(names)}; close: {cut['close']}"))
    for a in d["atHyps"]:
        r0, r1 = a["range"]
        new = at_have(src, a, a["name"], ccol(src, r0))
        out.append((r0, r1, "hypothesis rewrite", a["line"], a["decl"], [new.encode()],
                    src[r0:r1].decode().strip()))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mod")
    ap.add_argument("--passes", type=int, default=30)
    ap.add_argument("--again", action="store_true",
                    help="second pass on the current working copy: keep the earlier edit log and patch")
    a = ap.parse_args()
    mod = a.mod
    wp = os.path.join(ROOT, work.rel(mod))
    if not os.path.exists(wp):
        sys.exit(f"no piece-1 output at {wp}: run hoist.py {mod} first")
    before = open(wp, encoding="utf-8").read()
    log = []
    prev = f"{OUT}/{mod}.json"
    if a.again and os.path.exists(prev):
        log = [dict(e, round=1) for e in json.load(open(prev))["edits"]]
    total = 0
    skip, fails = set(), {}
    for p in range(a.passes):
        kept = 0
        src = open(wp, "rb").read()
        d = plans(mod, skip)
        if d["elabErrors"]:
            sys.exit("the working copy has elaboration errors")
        for b_ in d["blocks"]:
            if not b_["plan"]:
                skip.add(b_["key"])
        edits = []
        for start, end, kind, line, decl, vs, info in edits_of(src, d):
            # a block keeps its key when nearby edits move it (its replacement texts are tried in turn)
            key = (kind, decl, info)
            i = fails.get(key, 0)
            if i >= len(vs):
                continue
            edits.append(dict(start=start, end=end, text=vs[i], key=key,
                              rec=dict(pass_=p + 1, decl=decl, line=line, kind=kind, info=info)))
        kept_e = batch.apply_batch(mod, wp, edits)
        ids = {id(x) for x in kept_e}
        for ed in edits:
            rec = ed["rec"]
            ok = id(ed) in ids
            if not ok:
                fails[ed["key"]] = fails.get(ed["key"], 0) + 1
            rec["result"] = "kept" if ok else "reverted"
            kept += ok
            log.append(rec)
            print(f"pass {p+1} {rec['decl']} line {rec['line']}: {rec['kind']}: {rec['result']}  [{rec['info'][:100]}]", flush=True)
        total += kept
        # cuts can carry a nested step into a new step's proof: hoist it (piece 1)
        moved = hoist.run_passes(mod, wp, 10)
        for m_ in moved:
            if m_.get("result", "").startswith("moved") or m_.get("result", "").startswith("calc"):
                kept += 1
                log.append(dict(pass_=p + 1, decl=m_["decl"], line=m_["line"], kind="hoist " + m_["kind"],
                                info=m_["cls"], result="kept"))
        if kept == 0:
            break
    # statements unchanged (C1's check), H-form and nesting from the census
    rc0, e0, O, _ = work.extract(mod, None, "/tmp/e1-collapse-orig")
    rc1, e1, P, _ = work.extract(mod, ROOT, "/tmp/e1-collapse-new")
    on = {r["name"]: r["type"] for r in O}
    pn = {r["name"]: r["type"] for r in P}
    changed = [n for n in on if pn.get(n) != on[n]]
    final = hoist.census(mod, ROOT)
    os.makedirs(OUT, exist_ok=True)
    res = dict(module=mod, elabErrors=e1, statementsChanged=changed, nestedAfter=final["nested"],
               hformAfter=final["hform"], tacticTheorems=final["tacticTheorems"],
               hformList=final["hformList"], edits=log)
    json.dump(res, open(f"{OUT}/{mod}.json", "w"), indent=1, ensure_ascii=False)
    after = open(wp, encoding="utf-8").read()
    open(f"scripts/e1/edits/{mod}.collapse{'2' if a.again else ''}.patch", "w").writelines(difflib.unified_diff(
        before.splitlines(keepends=True), after.splitlines(keepends=True),
        fromfile=f"a/{work.rel(mod)}", tofile=f"b/{work.rel(mod)}"))
    print(json.dumps({k: v for k, v in res.items() if k not in ("edits", "hformList")}, ensure_ascii=False))
    for h in final["hformList"]:
        print(h)


if __name__ == "__main__":
    main()
