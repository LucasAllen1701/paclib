#!/usr/bin/env python3
"""M4a Stage A: family census by statement anti-unification.

Reads DATA/MODULE.tactics.jsonl (written by `lake exe paclib tactics`, which records every written
theorem's statement as paclib IR: implicit and instance arguments erased, de Bruijn binders) and:

1. converts each statement to a tree, ignoring binder names and binder info;
2. buckets statements by conclusion shape (number of ∀/→ binders, and the head and arity of the
   conclusion), so only plausible pairs are compared;
3. computes the least general generalization (LGG, first-order anti-unification; the same tuple of
   differing subterms is the same hole) of pairs, then grows families greedily with the n-ary LGG;
   a group of 2 or more is a *family* when its LGG has at most 3 holes and keeps at least 70% of
   every member's IR nodes;
4. classifies holes as `type` (closed types: ℕ vs ℤ), `constant` (one constant against another:
   Ici vs Iic, ⊤ vs ⊥, < vs ≤, WithTop vs WithBot) or `term` (anything else), and flags order-dual
   pairs;
5. writes OUT/census.json and prints the Stage A tables; applies the stop rule.
"""
import argparse, collections, itertools, json, os, re, sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "m1c"))
import compress as m1c  # noqa: E402  (corpus loading and the M1c size metric)

MAX_HOLES = 3
MIN_KEEP = 0.70

# ---------------------------------------------------------------------------------------------
# IR trees: tuples, hashable. ("c", name) | ("v", i) | ("app", f, a1..an) | ("pi", t, b)
# | ("lam", t, b) | ("let", t, v, b) | ("lit", repr) | ("sort", k)


def tree(j):
    if isinstance(j, str):
        return ("lit", j)
    k = j[0]
    if k in ("const", "const@"):
        return ("c", j[1])
    if k == "var":
        return ("v", j[1])
    if k in ("app", "app@"):
        return ("app",) + tuple(tree(x) for x in j[1:])
    if k in ("pi", "lam"):
        return (k, tree(j[3]), tree(j[4]))
    if k in ("let", "have"):
        return ("let", tree(j[2]), tree(j[3]), tree(j[4]))
    if k == "sort":
        return ("sort", j[1])
    if k in ("nat", "rawnat"):
        return ("lit", str(j[1]))
    return ("lit", json.dumps(j))


SIZES = {}


def size(t):
    s = SIZES.get(t)
    if s is None:
        s = 1 if t[0] in ("c", "v", "lit", "sort", "hole") else 1 + sum(size(x) for x in t[1:])
        SIZES[t] = s
    return s


def conclusion(t):
    n = 0
    while t[0] == "pi":
        t, n = t[2], n + 1
    return n, t


def bucket_key(t):
    n, c = conclusion(t)
    if c[0] == "app":
        head = c[1][1] if c[1][0] == "c" else c[1][0]
        return (n, head, len(c) - 2)
    return (n, c[0])


def lgg(ts, holes):
    """N-ary least general generalization. `holes` maps a tuple of subterms to a hole index and
    collects them; returns the generalization with ("hole", i) nodes."""
    first = ts[0]
    if all(t == first for t in ts):
        return first
    k = first[0]
    if all(t[0] == k and len(t) == len(first) for t in ts) and k in ("app", "pi", "lam", "let"):
        return (k,) + tuple(lgg(tuple(t[i] for t in ts), holes) for i in range(1, len(first)))
    if ts not in holes:
        holes[ts] = len(holes)
    return ("hole", holes[ts])


def hole_occurrences(g, acc):
    if g[0] == "hole":
        acc[g[1]] += 1
    elif g[0] in ("app", "pi", "lam", "let"):
        for x in g[1:]:
            hole_occurrences(x, acc)
    return acc


def family_ok(trees):
    holes = {}
    g = lgg(tuple(trees), holes)
    if len(holes) > MAX_HOLES:
        return None
    occ = hole_occurrences(g, collections.Counter())
    for i, t in enumerate(trees):
        lost = sum(occ[h] * size(sub[i]) for sub, h in holes.items())
        if (size(t) - lost) / size(t) < MIN_KEEP:
            return None
    return g, holes

# ---------------------------------------------------------------------------------------------
# hole kinds and duality


def has_var(t):
    if t[0] == "v":
        return True
    return t[0] in ("app", "pi", "lam", "let") and any(has_var(x) for x in t[1:])


def head(t):
    while t[0] == "app":
        t = t[1]
    return t[1] if t[0] == "c" else None


def hole_kind(subs, kinds):
    if all(not has_var(s) and head(s) and kinds.get(head(s)) in ("type", "typeFormer")
           for s in subs):
        return "type"
    if all(s[0] == "c" for s in subs):
        return "constant"
    return "term"


DUAL = [("sup", "inf"), ("Sup", "Inf"), ("top", "bot"), ("Top", "Bot"), ("max", "min"),
        ("Max", "Min"), ("Ici", "Iic"), ("Ioi", "Iio"), ("Ico", "Ioc"), ("upper", "lower"),
        ("Upper", "Lower"), ("Above", "Below"), ("LUB", "GLB"), ("succ", "pred"),
        ("Succ", "Pred"), ("Monotone", "Antitone"), ("le", "ge"), ("lt", "gt"),
        ("Coatom", "Atom"), ("coatom", "atom"), ("left", "right"), ("Left", "Right")]


def swap(name):
    out = name
    marks = []
    for i, (a, b) in enumerate(DUAL):
        out = out.replace(a, f"\0{2 * i}\0").replace(b, f"\0{2 * i + 1}\0")
    for i, (a, b) in enumerate(DUAL):
        out = out.replace(f"\0{2 * i}\0", b).replace(f"\0{2 * i + 1}\0", a)
    return out


def is_dual(holes):
    """A pair whose holes are all dual constants (Ici/Iic, ⊔/⊓, ⊤/⊥, …) or swapped arguments."""
    pairs = list(holes)
    if not pairs or len(pairs[0]) != 2:
        return False
    for a, b in pairs:
        if a[0] == "c" and b[0] == "c" and (swap(a[1]) == b[1] or swap(b[1]) == a[1]):
            continue
        if (b, a) in holes:      # a ≤ b against b ≤ a
            continue
        return False
    return True

# ---------------------------------------------------------------------------------------------
# printing (for examples)

INFIX = {"LE.le": "≤", "LT.lt": "<", "GE.ge": "≥", "GT.gt": ">", "Eq": "=", "Ne": "≠",
         "Iff": "↔", "And": "∧", "Or": "∨", "Max.max": "⊔", "Min.min": "⊓", "HAdd.hAdd": "+",
         "HMul.hMul": "*", "HSub.hSub": "-", "HDiv.hDiv": "/", "Membership.mem": "∈",
         "HasSubset.Subset": "⊆", "Inter.inter": "∩", "Union.union": "∪", "HSMul.hSMul": "•",
         "HasSSubset.SSubset": "⊂", "SDiff.sdiff": "\\", "HImp.himp": "⇨", "HPow.hPow": "^"}
CONST = {"Top.top": "⊤", "Bot.bot": "⊥", "Set.univ": "univ", "EmptyCollection.emptyCollection": "∅"}


def pp(t, names=None, depth=0, hole_text=None):
    names = names or []

    def p(t, names):
        k = t[0]
        if k == "hole":
            return hole_text(t[1]) if hole_text else f"?{t[1] + 1}"
        if k == "c":
            n = t[1]
            return CONST.get(n, n.split(".")[-1] if n.startswith(("Set.", "Finset.")) else n)
        if k == "v":
            i = t[1]
            return names[-1 - i] if i < len(names) else f"#{i}"
        if k in ("lit", "sort"):
            return {"type": "Type", "prop": "Prop"}.get(t[1], t[1]) if k == "sort" else t[1]
        if k == "app":
            f, args = t[1], t[2:]
            if f[0] == "c" and f[1] in INFIX and len(args) == 2:
                a, b = (p(x, names) for x in args)
                if f[1] == "Membership.mem":
                    a, b = b, a
                return f"({a} {INFIX[f[1]]} {b})"
            if f[0] == "c" and f[1] == "Not" and len(args) == 1:
                return f"¬{p(args[0], names)}"
            if f[0] == "c" and f[1] in CONST and not args:
                return CONST[f[1]]
            return "(" + " ".join([p(f, names)] + [p(x, names) for x in args]) + ")"
        if k in ("pi", "lam"):
            n = f"x{len(names)}"
            body = p(t[2], names + [n])
            ty = p(t[1], names)
            if k == "pi" and not has_loose0(t[2]):
                return f"{ty} → {body}"
            return f"{'∀' if k == 'pi' else 'fun'} ({n} : {ty}), {body}"
        return "…"
    return p(t, names)


def has_loose0(t, i=0):
    k = t[0]
    if k == "v":
        return t[1] == i
    if k in ("pi", "lam"):
        return has_loose0(t[1], i) or has_loose0(t[2], i + 1)
    if k == "let":
        return has_loose0(t[1], i) or has_loose0(t[2], i) or has_loose0(t[3], i + 1)
    if k == "app":
        return any(has_loose0(x, i) for x in t[1:])
    return False


def strip_pis(t):
    """Conclusion with binder names for printing: (names, conclusion)."""
    names = []
    while t[0] == "pi":
        names.append(f"x{len(names)}")
        t = t[2]
    return names, t

# ---------------------------------------------------------------------------------------------


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", default="data/m4a")
    ap.add_argument("--corpus", default="scripts/m1c/corpus.txt")
    ap.add_argument("--out", default="data/m4a/census.json")
    args = ap.parse_args()

    modules = open(args.corpus).read().split()
    files, thms = m1c.load(args.data, modules)
    recs = {}
    for f in files:
        for line in open(os.path.join(args.data, f"{f.module}.tactics.jsonl"), encoding="utf-8"):
            r = json.loads(line)
            recs[(f.module, r["start"])] = r
    items = []
    for t in thms:
        r = recs[(t.module, t.start)]
        if r["typeIR"] is None:
            continue
        items.append({"thm": t, "tree": tree(r["typeIR"]), "kinds": r["constKinds"],
                      "sig": m1c.bslice(next(f for f in files if f.module == t.module),
                                        r["declStart"], t.start).strip()})
    n_written = len(thms)
    print(f"{n_written} written theorems, {len(items)} statements in IR", flush=True)

    buckets = collections.defaultdict(list)
    for i, it in enumerate(items):
        buckets[bucket_key(it["tree"])].append(i)
    big = max(len(b) for b in buckets.values())
    print(f"{len(buckets)} buckets, largest {big}", flush=True)

    edges = collections.defaultdict(dict)
    pairs = 0
    for b in buckets.values():
        for i, j in itertools.combinations(b, 2):
            pairs += 1
            ti, tj = items[i]["tree"], items[j]["tree"]
            # cheap filter: sizes must be within the keep ratio of each other
            if min(size(ti), size(tj)) < MIN_KEEP * max(size(ti), size(tj)) * 0.75:
                continue
            r = family_ok([ti, tj])
            if r:
                g, holes = r
                score = size(g)
                edges[i][j] = edges[j][i] = score
    print(f"{pairs} pairs compared, {sum(len(v) for v in edges.values()) // 2} pairs generalize",
          flush=True)

    # greedy families: seed = most connected unassigned theorem; add neighbours while the n-ary
    # LGG still qualifies, best pairwise generalization first
    assigned = set()
    families = []
    order = sorted(edges, key=lambda i: -len(edges[i]))
    for seed in order:
        if seed in assigned:
            continue
        fam = [seed]
        for nb in sorted(edges[seed], key=lambda j: -edges[seed][j]):
            if nb in assigned:
                continue
            if family_ok([items[k]["tree"] for k in fam + [nb]]):
                fam.append(nb)
        if len(fam) >= 2:
            families.append(fam)
            assigned.update(fam)

    out_fams = []
    for fam in families:
        trees = [items[k]["tree"] for k in fam]
        g, holes = family_ok(trees)
        kinds = {}
        for it in (items[k] for k in fam):
            kinds.update(it["kinds"])
        hk = sorted({hole_kind(sub, kinds) for sub in holes}) or ["none"]
        mods = sorted({items[k]["thm"].module for k in fam})
        names, concl = strip_pis(g)

        def hole_text(h, holes=holes):
            sub = next(s for s, i in holes.items() if i == h)
            return "?" + "|".join(pp(x, [f"x{i}" for i in range(40)])[:24] for x in sub)
        out_fams.append({
            "members": [items[k]["thm"].name for k in fam],
            "modules": mods, "size": len(fam), "crossFile": len(mods) > 1,
            "holes": len(holes), "holeKinds": hk,
            "holeValues": [[pp(x, [f"x{i}" for i in range(40)]) for x in sub] for sub in holes],
            "dual": len(fam) == 2 and is_dual(holes),
            "proofChars": sum(items[k]["thm"].src_size for k in fam),
            "stmtNodes": [size(t) for t in trees], "lggNodes": size(g),
            "lgg": pp(concl, names), "signatures": [items[k]["sig"][:300] for k in fam],
            "theoremIdx": [items[k]["thm"].idx for k in fam],
        })
    out_fams.sort(key=lambda f: (-f["size"], -f["proofChars"]))

    # tables ------------------------------------------------------------------------------------
    total_chars = sum(t.src_size for t in thms)

    def row(label, fs):
        th = sum(f["size"] for f in fs)
        ch = sum(f["proofChars"] for f in fs)
        return {"label": label, "families": len(fs), "theorems": th,
                "theoremsPct": round(100 * th / n_written, 2), "proofChars": ch,
                "proofCharsPct": round(100 * ch / total_chars, 2)}
    F = out_fams
    table = [row("all families", F),
             row("size 2", [f for f in F if f["size"] == 2]),
             row("size 3+", [f for f in F if f["size"] >= 3]),
             row("within one file", [f for f in F if not f["crossFile"]]),
             row("across files", [f for f in F if f["crossFile"]]),
             row("order-dual pairs", [f for f in F if f["dual"]])]
    for kind in ("type", "constant", "term", "none"):
        table.append(row(f"has a {kind} hole" if kind != "none" else "no hole (same statement)",
                         [f for f in F if kind in f["holeKinds"]]))
    combo = collections.Counter("+".join(f["holeKinds"]) for f in F)
    for c, _ in combo.most_common():
        table.append(row(f"hole kinds exactly {c}", [f for f in F if "+".join(f["holeKinds"]) == c]))
    big3 = sum(f["size"] for f in F if f["size"] >= 3)
    stop = big3 < 0.05 * n_written
    result = {"writtenTheorems": n_written, "statements": len(items),
              "proofCharsTotal": total_chars, "buckets": len(buckets), "largestBucket": big,
              "pairsCompared": pairs, "table": table,
              "theoremsInFamilies3Plus": big3,
              "theoremsInFamilies3PlusPct": round(100 * big3 / n_written, 2),
              "stopRuleTriggers": stop, "families": F,
              "sizeHistogram": sorted(collections.Counter(f["size"] for f in F).items())}
    json.dump(result, open(args.out, "w"), indent=1, ensure_ascii=False)
    print(f"{'':28} {'fam':>5} {'thms':>6} {'%':>6} {'proof ch':>9} {'%':>6}")
    for r in table:
        print(f"{r['label']:28} {r['families']:5} {r['theorems']:6} {r['theoremsPct']:6} "
              f"{r['proofChars']:9} {r['proofCharsPct']:6}")
    print(f"family sizes: {result['sizeHistogram']}")
    print(f"theorems in families of size 3+: {big3} = {result['theoremsInFamilies3PlusPct']}% "
          f"of {n_written}; stop rule (< 5%) {'TRIGGERS' if stop else 'does not trigger'}")


if __name__ == "__main__":
    main()
