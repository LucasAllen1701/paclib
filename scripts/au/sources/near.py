#!/usr/bin/env python3
"""Near-misses: repeated statements that the antiunifier does not match, because they differ in a
constant, a relation (`≤` and `<`), an operation or a type (SPEC §7.1, "There is no generalization").

Reads the output of `paclib same --all` (scripts/au/a5/same_all.py) for every file of a project. Each
statement is read as printed: its variables are numbered, its hypotheses are split off, and every
constant is replaced by a placeholder for its class (number, relation, operation, type, other name).
Statements with the same skeleton are compared token by token. Two are a near-miss when at most
`--diffs` different replacements turn one into the other (`2 ↦ 3` counts once, however often).

Two kinds have no replacement: `CLASS`, when only the type classes differ, and `SAME TEXT`, when the statements print the same.
The second are matches that the antiunifier missed: Lean found an instance along another path (`ℕ` is a lattice in two ways), or a
number or a coercion is of another type.

This only makes a list for a person to read. It proves nothing, and no lemma comes from it.

--md writes the list for people to read, by what differs (docs/antiunifier-near-misses.md is made of these).

usage: near.py --out FILE.json [--md FILE.md] [--diffs 1] [--min-size 8] DIR...
"""
import argparse, collections, glob, json, os, re

TOKEN = re.compile(r"\.[A-Za-z][\w.']*|[A-Za-z_α-ωΑ-Ωℓ𝕜𝓝ℕℤℚℝℂ∞][\w.'!?✝₀-₉ₐ-ₜᵢⱼ𝕜]*|\d+|:=|[^\s\w]")
REL = {"≤", "<", "≥", ">", "=", "≠", "∣", "∈", "∉", "⊆", "⊂", "⊇", "≡", "∤", "~", "≈"}
OP = {"+", "*", "-", "/", "^", "⊓", "⊔", "∪", "∩", "∑", "∏", "•", "⨆", "⨅", "⋃", "⋂", "∧", "∨", "%", "min", "max"}
OP |= {"⊤", "⊥", "∅", "Finset.univ", "Set.univ", "∃", "∀"}
TYPE = {"ℕ", "ℤ", "ℚ", "ℝ", "ℂ", "Prop", "Bool", "ENNReal", "ENat", "EReal", "NNReal", "Rat", "Int", "Nat"}
OPEN, CLOSE = "([{⟨⦃", ")]}⟩⦄"


def split_top(ts):
    """A printed closed statement as (binder groups, hypotheses, conclusion), each a list of tokens."""
    groups, hyps = [], []
    while True:
        if ts and ts[0] == "∀":
            i, depth = 1, 0
            start = 1
            while i < len(ts):
                if ts[i] in OPEN:
                    depth += 1
                elif ts[i] in CLOSE:
                    depth -= 1
                elif ts[i] == "," and depth == 0:
                    break
                i += 1
            body = ts[start:i]
            if not body or body[0] not in OPEN:
                return groups, hyps, ts       # `∀ x ∈ s, …` or `∀ x, …`: part of the conclusion
            cur, depth = [], 0
            for t in body:
                depth += (t in OPEN) - (t in CLOSE)
                cur.append(t)
                if depth == 0:
                    groups.append(cur)
                    cur = []
            ts = ts[i + 1:]
            continue
        depth, cut = 0, None
        for i, t in enumerate(ts):
            if t in OPEN:
                depth += 1
            elif t in CLOSE:
                depth -= 1
            elif depth == 0 and t in ("∀", "∃", "fun", "∑", "∏", "∃!", "↔", "let", "have", "⋃", "⋂", "⨆", "⨅"):
                break       # an arrow after this is inside its body
            elif depth == 0 and t == "→":
                cut = i
                break
        if cut is None:
            return groups, hyps, ts
        hyps.append(ts[:cut])
        ts = ts[cut + 1:]


def additive(t):
    """A token of the multiplicative version of the same statement, as `to_additive` pairs them."""
    t = {"∑": "∏", "+": "*", "0": "1", "-": "/", "•": "^", "⨁": "⨂"}.get(t, t)
    t = re.sub(r"(?<![a-z])Add(?=[A-Z])", "", t)
    return re.sub(r"\bZero|(?<=[a-z])Zero", "One", re.sub(r"(?<=[a-z_])sum|^sum|Sum", "prod", t))


def cls(t):
    if t.isdigit():
        return "NUM"
    if t in REL:
        return "REL"
    if t in OP:
        return "OP"
    if t in TYPE:
        return "TYPE"
    return "NAME" if re.match(r"[^\W\d]", t) else None


def cards(ts):
    """`#s` written as `s.card`: which of the two is printed depends on what the file has open."""
    out, i = [], 0
    while i < len(ts):
        if ts[i] != "#" or i + 1 == len(ts):
            out.append(ts[i])
            i += 1
            continue
        j, depth = i + 1, 0
        while True:
            depth += (ts[j] in OPEN) - (ts[j] in CLOSE)
            j += 1
            if depth <= 0 or j == len(ts):
                break
        body = cards(ts[i + 1:j])
        out += body[:-1] + [body[-1] + ".card"] if len(body) == 1 else body + [".card"]
        i = j
    return out


def read(text, binders):
    """The tokens of a statement with variables numbered, and its skeleton."""
    text = re.sub(r"([)}\]⟩])\.card\b", r"\1 .card", text)
    groups, hyps, concl = split_top(cards(TOKEN.findall(text)))
    num, types, insts = {}, [], []
    for g in groups:
        if ":" not in g:
            return None
        k = g.index(":")
        names, ty = g[1:k], g[k + 1:-1]
        if g[0] == "[":
            insts.append(ty)
            continue
        if all(re.match(r"h|this", n) for n in names) and any(cls(t) == "REL" for t in ty):
            hyps.append(ty)
            continue
        for n in names:
            num[n] = f"v{len(num)}"
            types.append(ty)

    def name(ts, loc):
        out = []
        for i, t in enumerate(ts):
            head, _, rest = t.partition(".")
            if head in num:
                out += [num[head]] + (["." + rest] if rest else [])
            elif head in loc or (t not in TYPE and i and ts[i - 1] in ("fun", "∃", "∀", "∑", "∏", "⨆", "⨅", "⋃", "⋂", "∃!")
                                 and re.match(r"[^\W\d]", t)):
                out += [loc.setdefault(head, f"b{len(loc)}")] + (["." + rest] if rest else [])
            else:
                out.append(t)
        return out

    def skel(ts):
        return [t if re.fullmatch(r"[vb]\d+", t) else (cls(t.lstrip(".")) or t) for t in ts]

    hy = sorted((name(h, {}) for h in hyps), key=lambda h: (skel(h), h))
    parts = [name(t, {}) for t in types] + [["⊢"]] + [x for h in hy for x in (h, ["→"])] + [name(concl, {})]
    toks = [t for p in parts for t in p + [";"]]
    return toks, " ".join(skel(toks)), sorted(" ".join(name(i, {})) for i in insts)


KINDS = [("NUM", "A number differs"), ("REL", "A relation differs"), ("OP", "An operation differs"), ("TYPE", "A type differs"),
         ("NAME", "Another name differs"), ("CLASS", "Only the type classes differ"), ("SAME TEXT", "The same text, but not matched")]


def markdown(fams):
    """The families, each once, under the first of KINDS that differs in it."""
    out, left = [], list(fams)
    for k, title in KINDS:
        here = [F for F in left if k in F["kinds"]]
        left = [F for F in left if k not in F["kinds"]]
        if not here:
            continue
        out.append(f"### {title}: {len(here)}\n")
        for F in here:
            d = [x for x in F["diffs"]]
            out.append("- " + (", ".join(f"`{x}`" for x in d[:3]) + (f" and {len(d) - 3} more" if len(d) > 3 else "") if d else "Nothing in the text"))
            for s in F["statements"]:
                places = list(dict.fromkeys(m.split(": ", 1)[1].split(" / ")[0] for m in s["members"]))
                more = f" and {len(places) - 2} more" if len(places) > 2 else ""
                out.append(f"  - `{s['display']}` ({', '.join(f'`{x}`' for x in places[:2])}{more})")
        out.append("")
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", required=True)
    ap.add_argument("--md")
    ap.add_argument("--diffs", type=int, default=1)
    ap.add_argument("--min-size", type=int, default=8, help="least number of tokens after the variables")
    ap.add_argument("dirs", nargs="+")
    a = ap.parse_args()
    stmts, unread = {}, 0
    for d in a.dirs:
        for f in sorted(glob.glob(os.path.join(d, "*.json"))):
            mod = os.path.basename(f)[:-5]
            if mod.startswith("_"):
                continue
            for g in json.load(open(f))["groups"]:
                s = stmts.setdefault(g["key"], dict(display=re.sub(r"\s+", " ", g["display"]), members=[],
                                                    binders=g["binders"]))
                s["members"] += [f"{mod}: {m['decl']}" + (f" / {m['step']}" if m["kind"] == "step" else "")
                                 for m in g["members"]]
    bysk = collections.defaultdict(list)
    for k, s in stmts.items():
        r = read(s["display"], s["binders"])
        if r is None or s["display"].endswith("…"):
            unread += 1
            continue
        s["toks"], sk, s["insts"] = r
        if len(s["toks"]) - s["toks"].index("⊢") >= a.min_size:
            bysk[sk].append(k)
    pairs, twins = [], 0
    for ks in bysk.values():
        for i, x in enumerate(ks):
            for y in ks[i + 1:]:
                A, B = stmts[x]["toks"], stmts[y]["toks"]
                diff = {(p, q) for p, q in zip(A, B) if p != q}
                mult = lambda ts: [additive(t).removeprefix("Mul") for t in ts]
                if mult(A) == mult(B) and (diff or stmts[x]["insts"] != stmts[y]["insts"]):
                    twins += 1      # an additive pair: `to_additive` already writes one from the other
                    continue
                if len(diff) <= a.diffs:
                    kinds = sorted({cls(p.lstrip(".")) for p, _ in diff}) or \
                        ["CLASS" if stmts[x]["insts"] != stmts[y]["insts"] else "SAME TEXT"]
                    pairs.append((x, y, sorted(diff), kinds))
    # families: the connected components of the pairs
    root = {}
    def find(x):
        while root.setdefault(x, x) != x:
            x = root[x]
        return x
    for x, y, _, _ in pairs:
        root[find(x)] = find(y)
    fam = collections.defaultdict(lambda: dict(keys=set(), diffs=set(), kinds=set()))
    for x, y, d, k in pairs:
        F = fam[find(x)]
        F["keys"] |= {x, y}
        F["diffs"] |= {f"{p} ↦ {q}" for p, q in d}
        F["kinds"] |= set(k)
    out = []
    for F in fam.values():
        ms = [dict(key=k, display=stmts[k]["display"], members=stmts[k]["members"]) for k in sorted(F["keys"])]
        out.append(dict(kinds=sorted(F["kinds"]), diffs=sorted(F["diffs"]), statements=ms,
                        places=sum(len(m["members"]) for m in ms)))
    out.sort(key=lambda F: (-len(F["statements"]), -F["places"]))
    json.dump(out, open(a.out, "w"), indent=1, ensure_ascii=False)
    if a.md:
        open(a.md, "w").write(markdown(out))
    n = collections.Counter("+".join(F["kinds"]) for F in out)
    print(f"{len(stmts)} statements, {unread} not read; {twins} additive pairs left out; {len(out)} families of near-misses, "
          f"{sum(len(F['statements']) for F in out)} statements in them")
    print("by what differs:", dict(n.most_common()))


if __name__ == "__main__":
    main()
