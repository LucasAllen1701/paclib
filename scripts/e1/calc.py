"""E1 batches: calc blocks become a series of steps (the owner's rule, 2026-12-16, final calc
blocks included).

A main-chain `calc` (the theorem's final item, or the whole proof of a main-chain `have`)

    calc a = b := p₁
      _ ≤ c := p₂

becomes

    have hc_1 : a = b := p₁
    have hc_2 : b ≤ c := p₂
    exact Trans.trans hc_1 hc_2          -- or `have h : T := by exact Trans.trans hc_1 hc_2`

Each step's relation is the calc's own text, with `_` replaced by the previous right-hand side
(in parentheses when it is a binder form such as `∑ i ∈ s, f i`). Kept only where the file still
compiles (each calc is one edit). Steps from a `have h` are named `h_1`, `h_2`, …; steps of a
final calc `hc_1`, …; names already in the declaration are avoided.

Usage: python3 scripts/e1/calc.py MODULE
"""
import json, os, re, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, HERE)
import work  # noqa: E402
import batch  # noqa: E402
from shape import shape, ROOT  # noqa: E402
from hoist import fmt_have, top_level_op  # noqa: E402

IDENT = r"[^\s:()\[\]{}⟨⟩,]+"
BINDER = re.compile(r"^\s*(∑|∏|∀|∃|fun\b|λ|if\b|⨆|⨅|⋃|⋂|∫|let\b|have\b|show\b)")


def paren(t):
    t = t.strip()
    if BINDER.match(t) or top_level_op(t):
        return f"({t})"
    return t


def fresh(base, i, decl_text, taken):
    j = 1
    while True:
        nm = f"{base}_{i}" + ("" if j == 1 else f"_{j}")
        if nm not in taken and not re.search(r"(?<![\w'.])" + re.escape(nm) + r"(?![\w'])", decl_text):
            taken.add(nm)
            return nm
        j += 1


def plan(src, t, c):
    b = src
    steps = c["steps"]
    if not steps:
        return None, "no steps"
    a0 = c["item"][0]
    ls = b.rfind(b"\n", 0, a0) + 1
    bullet = b[ls:a0].decode()
    if bullet.strip() and bullet.strip() not in ("·", "."):
        return None, "the calc does not start its line"
    # a calc right after a bullet (`· calc`): the steps keep the bullet on their first line
    tcol = len(bullet)
    end = c["item"][1]
    le = b.find(b"\n", end)
    le = len(b) if le < 0 else le + 1
    if b[end:le].strip():
        return None, "text after the calc on its last line"
    decl_text = b[t["range"][0]:t["range"][1]].decode()
    if c["where"] == "step":
        head = b[a0:c["proof"][0]].decode()
        m = re.match(r"(have\s+(" + IDENT + r")\s*:.*?):=\s*$", head, re.S)
        if not m:
            return None, "the step is not `have h : T := …`"
        base, hdr = m.group(2), " ".join(m.group(1).split())
    elif c["where"] == "final":
        base, hdr = "hc", None
    else:
        return None, "a calc in the middle of the chain"
    taken, names, out, prev = set(), [], "", None
    for i, st in enumerate(steps):
        rel = b[st["rel"][0]:st["rel"][1]].decode().strip()
        if st["proof"] is None:  # `calc a` then `_ = b := …`
            if i != 0:
                return None, "a step without a proof"
            prev = rel
            continue
        proof = b[st["proof"][0]:st["proof"][1]].decode()
        parts = st.get("parts")
        if parts:
            # sides and relation from the syntax tree (the owner's decision of 2026-12-18)
            lhs = b[parts["lhs"][0]:parts["lhs"][1]].decode().strip()
            op, rhs = parts["op"], b[parts["rhs"][0]:parts["rhs"][1]].decode().strip()
            if lhs == "_":
                if prev is None:
                    return None, "cannot read a calc step"
                ty = f"{paren(prev)} {op} {rhs}"
            else:
                ty = rel
        elif rel.startswith("_"):
            mm = re.match(r"_\s*(\S+)\s*(.*)$", rel, re.S)
            if not mm or prev is None:
                return None, "cannot read a calc step"
            op, rhs = mm.group(1), mm.group(2).strip()
            ty = f"{paren(prev)} {op} {rhs}"
        else:
            sp = top_level_op(rel)
            if not sp:
                return None, "cannot split a calc relation"
            ty, rhs = rel, sp[2]
        if "\n" in ty:
            ty = " ".join(ty.split())
        prev = rhs
        nm = fresh(base, len(names) + 1, decl_text, taken)
        names.append(nm)
        out += fmt_have(nm, ty, proof, tcol)
    if not names:
        return None, "no steps"
    chain = names[-1]
    for nm in reversed(names[:-1]):
        chain = f"Trans.trans {nm} ({chain})" if " " in chain else f"Trans.trans {nm} {chain}"
    if hdr:
        out += " " * tcol + f"{hdr} := by exact {chain}\n"
    else:
        out += " " * tcol + f"exact {chain}\n"
    if bullet.strip():
        out = bullet + out[tcol:]
    return dict(start=ls, end=le, text=out.encode()), None


def main():
    mod = sys.argv[1]
    wp = os.path.join(ROOT, work.rel(mod))
    log, failed = [], set()
    for rnd in range(2):
        src = open(wp, "rb").read()
        d = shape(mod)
        edits = []
        for t in d["theorems"]:
            for c in t.get("calcs", []):
                key = (t["decl"], src[c["item"][0]:c["item"][1]])
                if key in failed:
                    continue
                e, why = plan(src, t, c)
                rec = dict(decl=t["decl"], line=t["line"], where=c["where"], steps=len(c["steps"]), round=rnd + 1)
                if e is None:
                    if rnd == 0:
                        log.append(dict(rec, result=f"skipped: {why}"))
                    continue
                edits.append(dict(e, rec=rec, key=key))
        # one edit per span; nested spans (a step calc inside a final calc's proof) wait a round
        edits.sort(key=lambda e: e["start"])
        sel = []
        for e in edits:
            if sel and e["start"] < sel[-1]["end"]:
                continue
            sel.append(e)
        if not sel:
            break
        kept = batch.apply_batch(mod, wp, sel)
        ids = {id(e) for e in kept}
        for e in sel:
            log.append(dict(e["rec"], result="kept" if id(e) in ids else "reverted"))
            if id(e) not in ids:
                failed.add(e["key"])
        if not kept:
            break
    os.makedirs("data/e1/calc", exist_ok=True)
    json.dump(log, open(f"data/e1/calc/{mod}.json", "w"), indent=1, ensure_ascii=False)
    k = sum(1 for x in log if x["result"] == "kept")
    print(f"{mod}: calc blocks turned into steps {k} of {len(log)}")


if __name__ == "__main__":
    main()
