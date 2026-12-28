"""Find the shapes that recur in proofs (SPEC §8.3, "Patterns census").

Input: the output of `lake exe paclib patterns` (`Paclib/Tactic/Patterns.lean`), one tree for each proof. A node of a tree is a tuple
`(label, child, ...)`. The leaf `_` is a fact with a name, and `○` an object.

A *pattern* is a tree with holes, and a hole stands for any proof. It *occurs* in a proof if it fits the proof or a part of it. The search
finds every pattern

* that occurs in at least `min_support` theorems;
* of which no hole can be filled in without losing a theorem (it is *closed*).
"""
import collections, json, multiprocessing, re

HOLE = ("?",)
LEAVES = {"_", "?", "○", "nil", "done", "list"}
FUN = {"fun x ↦ %e", "fun h ↦ %e"}


def tree(j):
    return (j,) if isinstance(j, str) else (j[0], *map(tree, j[1:]))


def load(paths):
    rows, infos = [], []
    for p in paths:
        for line in open(p):
            r = json.loads(line)
            if "decl" in r:
                r["tree"] = tree(r["tree"])
                rows.append(r)
            else:
                infos.append(r)
    return rows, infos


def size(t):
    """The number of lemmas, tactics and constructors in a tree."""
    return (t[0] not in LEAVES and t[0] != "cons") + sum(map(size, t[1:]))


def nodes(t):
    yield t
    for c in t[1:]:
        yield from nodes(c)


def simplify(t, inside):
    """The tree without what hides that two shapes are the same: how many variables a `fun` names, and which lemmas a `rw` or `simp` has.
    The proofs inside such a list are added to `inside`."""
    if t[0] in ("cons", "nil"):
        while t[0] == "cons":
            e = t[1][1] if t[1][0] == "← %e" else t[1]
            e = simplify(e, inside)
            if size(e):
                inside.append(e)
            t = t[2]
        return ("list",)
    if t[0] in FUN:
        while t[0] in FUN:
            t = t[1]
        return ("fun … ↦ %e", simplify(t, inside))
    return (t[0], *(simplify(c, inside) for c in t[1:]))


def simplified(rows):
    """The rows with their trees simplified, and a row of kind `inside` for each proof inside a list."""
    out = []
    for r in rows:
        inside = []
        out.append({**r, "tree": simplify(r["tree"], inside)})
        out += [{**r, "tree": e, "kind": "inside"} for e in inside]
    return out


def fits(p, t):
    """Does the pattern `p` fit the tree `t`?"""
    return p == HOLE or (p[0] == t[0] and len(p) == len(t) and all(map(fits, p[1:], t[1:])))


def occurs(p, t):
    return any(fits(p, u) for u in nodes(t))


# ---- printing

def text(t, slot="%s"):
    """A tree as Lean text. `slot` is the kind of the slot that it stands in."""
    tactic = is_tactic(t)
    if slot == "%t":
        s = text(t, "%s")
        return f"({s})" if "; " in s or "<;>" in s else s
    if slot == "%s":
        if t in (HOLE, ("_",)):
            return "…" if t == HOLE else "exact _"
        s = body(t)
        return s if tactic else "exact " + s
    if t == HOLE:
        return "_"
    s = body(t)
    if tactic:
        s = "by " + s
    if slot == "%a" and " " in s and not s.startswith("⟨"):
        return "(" + s + ")"
    return s


def is_tactic(t):
    return t[0].endswith("‖t")


def items(t):
    out = ["…"] if t[0] == "list" else []
    while t[0] == "cons":
        out.append(text(t[1], "%e"))
        t = t[2]
    if t == HOLE:
        out.append("…")
    return ", ".join(out)


def body(t):
    lab = t[0].split("‖")[0]
    if t[0].startswith("⟨"):
        # `⟨a, ⟨b, c⟩⟩` as `⟨a, b, c⟩`
        kids = list(t[1:])
        while kids[-1][0].startswith("⟨"):
            kids[-1:] = kids[-1][1:]
        return "⟨" + ", ".join(text(c, "%e") for c in kids) + "⟩"
    if t[0] == "cons":
        return "…, " + items(t) + ", …"
    kids = iter(t[1:])

    def fill(m):
        c = next(kids)
        return items(c) if m.group() == "%l" else text(c, m.group())
    s = re.sub(r"%[aeslt]", fill, lab)
    # `fun x ↦ fun h ↦ p` as `fun x h ↦ p`
    while re.search(r"fun ([^↦()]*) ↦ fun ([^↦()]*) ↦", s):
        s = re.sub(r"fun ([^↦()]*) ↦ fun ([^↦()]*) ↦", r"fun \1 \2 ↦", s)
    return s


# ---- mining

class Miner:
    def __init__(self, rows, min_support=3):
        self.min_support = min_support
        self.rows = rows
        self.decl = [r["module"] + ":" + r["decl"] for r in rows]
        self.roots = collections.defaultdict(list)
        for i, r in enumerate(rows):
            for t in nodes(r["tree"]):
                if t[0] not in LEAVES:
                    self.roots[t[0], len(t)].append((i, t))

    def support(self, occ):
        return len({self.decl[i] for i, _ in occ})

    @staticmethod
    def at(t, path):
        for k in path:
            t = t[k]
        return t

    def groups(self, occ, path):
        g = collections.defaultdict(list)
        for i, t in occ:
            c = self.at(t, path)
            if c[0] != "_":
                g[c[0], len(c)].append((i, t))
        return g

    def mine_root(self, key):
        occ = self.roots[key]
        out = []

        def go(shape, occ, todo, kept):
            """`shape`: the labels by path. `todo`: holes to decide on, `kept`: holes that stay."""
            if not todo:
                n = self.support(occ)
                for p in kept:
                    if any(self.support(o) == n for o in self.groups(occ, p).values()):
                        return
                out.append((self.build(shape, ()), occ))
                return
            p, rest = todo[0], todo[1:]
            n = self.support(occ)
            full = False
            for (l, k), o in self.groups(occ, p).items():
                m = self.support(o)
                if m >= self.min_support:
                    full |= m == n
                    go({**shape, p: (l, k)}, o, tuple(p + (j,) for j in range(1, k)) + rest, kept)
            if not full:
                go(shape, occ, rest, kept + (p,))
        if self.support(occ) >= self.min_support:
            go({(): key}, occ, tuple((j,) for j in range(1, key[1])), ())
        return out

    def build(self, shape, p):
        if p not in shape:
            return HOLE
        l, k = shape[p]
        return (l, *(self.build(shape, p + (j,)) for j in range(1, k)))

    def summary(self, t, occ):
        kinds = collections.defaultdict(set)
        for i, _ in occ:
            r = self.rows[i]
            kinds["steps" if r["kind"] == "step" else "goals"].add(i)
        # the example is the shortest proof that it occurs in, a proof of a goal if there is one
        best = min(occ, key=lambda o: (self.rows[o[0]]["kind"] == "step", len(self.rows[o[0]]["text"]), self.decl[o[0]]))
        return {"tree": t, "text": text(t), "size": size(t), "decls": sorted({self.decl[i] for i, _ in occ}),
                "files": sorted({self.rows[i]["module"] for i, _ in occ}), "goals": sorted(kinds["goals"]), "steps": sorted(kinds["steps"]),
                "top": sorted({i for i, u in occ if u == self.rows[i]["tree"] and self.rows[i]["kind"] != "inside"}), "example": best[0]}


_miner = None


def _work(key):
    return [_miner.summary(t, o) for t, o in _miner.mine_root(key)]


def mine(miner, jobs=4):
    global _miner
    _miner = miner
    keys = sorted((k for k, o in miner.roots.items() if len(o) >= miner.min_support), key=lambda k: -len(miner.roots[k]))
    if jobs == 1:
        return [p for k in keys for p in _work(k)]
    with multiprocessing.get_context("fork").Pool(jobs) as pool:
        return [p for ps in pool.imap_unordered(_work, keys, chunksize=2) for p in ps]
