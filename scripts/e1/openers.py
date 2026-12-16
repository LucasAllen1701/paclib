"""E1 batches: openers in a theorem's main chain (SPEC §8, 2026-12-16).

1. A tactic that rewrites hypotheses (`rw … at h`, `unfold F at *`, `simp … at h ⊢`) becomes one
   step per hypothesis it changed, `have h : T' := by rwa … at h` / `simpa … using h` / `exact h`,
   followed by its goal-only form if it also changed the goal.
2. A tactic that only reshapes the goal (`unfold`, `rw`, `simp`, `change`, …, the same hypotheses
   before and after) and is followed by steps moves to just before the final call: steps do not
   depend on the goal. The final call and the moved tactics are then one block for
   `collapse.py`, which folds them into one call or cuts them.

Each change is kept only if the file still compiles. Usage: python3 scripts/e1/openers.py MODULE
"""
import json, os, re, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, HERE)
import work  # noqa: E402
import batch  # noqa: E402
from shape import shape, ROOT  # noqa: E402

MOVABLE_OVER = {"have", "obtain", "set", "let", "choose", "haveI", "letI"}


def line_span(src, a, b):
    ls = src.rfind(b"\n", 0, a) + 1
    le = src.find(b"\n", b)
    return ls, (len(src) if le < 0 else le + 1)


def split_at(text):
    """(core, location) of `tac … at loc`."""
    m = re.search(r"\s+at\s+([^\n]*)$", text, re.S)
    if not m:
        return text, None
    return text[:m.start()], m.group(1).strip()


def names_in(core, word):
    if word in ("unfold", "delta"):
        return [x for x in core.split()[1:] if x]
    m = re.search(r"\[(.*)\]", core, re.S)
    if not m:
        return []
    return [x.strip() for x in m.group(1).split(",") if x.strip()]


def hyp_variants(core, word, h):
    if word in ("rw", "rewrite", "nth_rw", "nth_rewrite"):
        return [re.sub(r"^(rw|rewrite)", "rwa", core, count=1) + f" at {h}" if word in ("rw", "rewrite") else None,
                f"simpa only [{', '.join(names_in(core, word))}] using {h}"]
    if word in ("unfold", "delta", "dsimp", "change"):
        return [f"exact {h}", f"simpa only [{', '.join(names_in(core, word))}] using {h}"]
    if word in ("simp", "simp_rw", "norm_num", "field_simp", "push_neg", "simp_all", "push_cast"):
        only = " only" if re.match(r"simp\s+only", core) else ""
        ns = names_in(core, word)
        return [f"simpa{only}{' [' + ', '.join(ns) + ']' if ns else ''} using {h}",
                f"simpa{' [' + ', '.join(ns) + ']' if ns else ''} using {h}"]
    return [None]


def at_edits(src, t, fails):
    out = []
    for it in t["items"]:
        if not it or it["kind"] != "at" or not it["hyps"]:
            continue
        a, b = it["range"]
        text = src[a:b].decode()
        core, loc = split_at(text)
        if loc is None:
            continue
        ls = src.rfind(b"\n", 0, a) + 1
        ind = src[ls:a].decode()
        if ind.strip():
            continue
        key = (it["word"], t["decl"], text)
        k = fails.get(key, 0)
        parts = []
        ok = True
        for h in it["hyps"]:
            vs = [v for v in hyp_variants(core, it["word"], h["name"]) if v]
            if k >= len(vs):
                ok = False
                break
            parts.append(f"have {h['name']} : {h['type']} := by {vs[k]}")
        if not ok or not parts:
            continue
        if it["goalChanged"]:
            parts.append(core)
        out.append(dict(start=a, end=b, text=("\n" + ind).join(parts).encode(), key=key,
                        rec=dict(decl=t["decl"], line=t["line"], kind="at", text=text[:80])))
    return out


def move_edits(src, t):
    items = [i for i in t["items"] if i]
    if len(items) < 3:
        return []
    last = items[-1]
    movers = []
    for j, it in enumerate(items[:-1]):
        if it["kind"] != "goal":
            continue
        between = items[j + 1:-1]
        if not any(x["kind"] == "step" for x in between):
            continue
        if all((x["kind"] == "step" and x["word"] in MOVABLE_OVER) or x["kind"] == "goal" for x in between):
            movers.append(it)
    if not movers:
        return []
    la = last["range"][0]
    ls = src.rfind(b"\n", 0, la) + 1
    ind = src[ls:la]
    if ind.strip():
        return []
    edits, texts = [], []
    for it in movers:
        a, b = it["range"]
        s0, s1 = line_span(src, a, b)
        if src[s0:a].strip() or src[b:s1].strip():
            return []
        texts.append(src[a:b])
        edits.append(dict(start=s0, end=s1, text=b"", group=f"move {t['decl']}"))
    edits.append(dict(start=ls, end=ls, text=b"".join(ind + x + b"\n" for x in texts), group=f"move {t['decl']}",
                      rec=dict(decl=t["decl"], line=t["line"], kind="move", text=" / ".join(x.decode()[:40] for x in texts))))
    return edits


def split_args(t):
    """Top-level comma-separated parts of t."""
    out, depth, cur = [], 0, ""
    for ch in t:
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur)
            cur = ""
        else:
            cur += ch
    out.append(cur)
    return [x.strip() for x in out]


def set_edits(src, t, dsrc, fails):
    """Long witnesses of a `use`/`exists` become `set x : T := e with hx` before it (SPEC §8)."""
    out = []
    for it in t["items"]:
        if not it or it["kind"] != "witness" or it["word"] not in ("use", "exists"):
            continue
        a, b = it["range"]
        text = src[a:b].decode()
        args = split_args(text[len(it["word"]):])
        ws = it["witnesses"]
        ls = src.rfind(b"\n", 0, a) + 1
        ind = src[ls:a].decode()
        if ind.strip():
            continue
        sets, new_args, used = [], [], set()
        for j, arg in enumerate(args):
            if j < len(ws) and len(arg) > 25 and not re.fullmatch(r"[\w.'₀-₉]+", arg) and "\n" not in ws[j]["type"]:
                nm = ws[j]["binder"]
                while re.search(r"(?<![\w.])" + re.escape(nm) + r"(?![\w'₀-₉])", dsrc) or nm in used:
                    nm += "'"
                used.add(nm)
                arg1 = " ".join(arg.split())
                sets.append(f"set {nm} : {ws[j]['type']} := {arg1} with h{nm}")
                new_args.append(nm)
            else:
                new_args.append(" ".join(arg.split()))
        if not sets:
            continue
        key = ("set", t["decl"], text)
        k = fails.get(key, 0)
        if k >= 2:
            continue
        tail = [f"{it['word']} {', '.join(new_args)}"]
        if k == 1:
            # the rest of the proof may need the witnesses unfolded again
            tail.append("simp only [" + ", ".join(x.split(" with ")[1] for x in sets) + "]")
        new = ("\n" + ind).join(sets + tail)
        out.append(dict(start=a, end=b, text=new.encode(), key=key,
                        rec=dict(decl=t["decl"], line=t["line"], kind="set", text=" / ".join(sets)[:80])))
    return out


def main():
    mod = sys.argv[1]
    wp = os.path.join(ROOT, work.rel(mod))
    log, fails = [], {}
    for rnd in range(4):
        src = open(wp, "rb").read()
        d = shape(mod)
        if d["elabErrors"]:
            sys.exit("the working copy has elaboration errors")
        edits = []
        for t in d["theorems"]:
            if re.match(r"(.*\.)?e1_\d+$", t["decl"]):
                continue
            ae = at_edits(src, t, fails)
            if not ae:
                a, b = t["range"]
                ae = set_edits(src, t, src[a:b].decode(), fails)
            edits += ae if ae else move_edits(src, t)
        print(f"round {rnd + 1}: {len(edits)} edits", flush=True)
        if not edits:
            break
        kept = batch.apply_batch(mod, wp, edits)
        ids = {id(e) for e in kept}
        n = 0
        for e in edits:
            if "rec" not in e:
                continue
            ok = id(e) in ids
            if not ok and "key" in e:
                fails[e["key"]] = fails.get(e["key"], 0) + 1
            n += ok
            log.append(dict(e["rec"], round=rnd + 1, result="kept" if ok else "reverted"))
            print(f"{e['rec']['decl']} {e['rec']['kind']}: {'kept' if ok else 'reverted'}  [{e['rec']['text'][:70]}]", flush=True)
        if n == 0 and not fails:
            break
    os.makedirs("data/e1/openers", exist_ok=True)
    json.dump(log, open(f"data/e1/openers/{mod}.json", "w"), indent=1, ensure_ascii=False)


if __name__ == "__main__":
    main()
