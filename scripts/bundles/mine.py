"""Find the sets of hypotheses that several statements share (SPEC §9.2, "Bundles").

Input: the output of `lake exe paclib bundles` (`Paclib/Tactic/Bundles.lean`). Each statement is a list of hypotheses, and each
hypothesis is a label with the variables it is about. A *bundle* is a set of hypotheses

* that is connected: one can go from any of them to any other through shared variables that stand for terms. Sharing only a
  type does not count, so `0 < a` and `0 < b` alone are not a bundle;
* that occurs in at least `min_support` declarations, up to renaming variables;
* to which nothing can be added without losing a declaration (it is *closed*).

The search grows a bundle one hypothesis at a time and keeps, for every place where it occurs, which variable is which.
"""
import collections, json, multiprocessing, zlib


def load(path):
    """The labels, the statements and the counts of one file of `paclib bundles`."""
    labels, rows, info = {}, [], {}
    with open(path) as f:
        for line in f:
            r = json.loads(line)
            if "label" in r:
                labels[r["label"]] = r
            elif "decl" in r:
                rows.append(r)
            else:
                info = r
    return labels, rows, info


def h(*x):
    return zlib.crc32(repr(x).encode())


def shape_key(items):
    """A key for a set of items (label, alternatives), each alternative a tuple of variables: the same for two sets that
    are the same up to renaming variables. Colours of variables are refined until they settle."""
    vs = {v for _, alts in items for v in alts[0]}
    col = dict.fromkeys(vs, 0)
    n = 0
    while True:
        seen = collections.defaultdict(list)
        for l, alts in items:
            ic = h(l, sorted(tuple(col[v] for v in a) for a in alts))
            for v in set(alts[0]):
                seen[v].append((ic, sorted(tuple(i for i, w in enumerate(a) if w == v) for a in alts)))
        col = {v: h(col[v], sorted(seen[v])) for v in vs}
        m = len(set(col.values()))
        if m == n or m == len(vs):
            break
        n = m
    return (len(items), len(vs), tuple(sorted(h(l, sorted(tuple(col[v] for v in a) for a in alts)) for l, alts in items)))


class Miner:
    def __init__(self, labels, rows, classes=False, min_support=3, max_places=60):
        """`classes`: bundle class assumptions (`[Group G]`), tied together by types, and not hypotheses."""
        self.min_support, self.max_places = min_support, max_places
        tie = "tx" if classes else "x"
        count = collections.Counter()
        self.rows, self.src = [], []
        for r in rows:
            items = {}
            for it in r["items"]:
                l = labels[it[0]]
                if l["class"] == classes and any(k in tie for k in l["kinds"]):
                    alts = tuple(sorted({tuple(a) for a in it[1:]}))
                    items[it[0], alts] = None
            if len(items) >= 2:
                self.rows.append(list(items))
                self.src.append(r)
                count.update({l for l, _ in items})
        # rare labels first: a bundle is grown from its rarest label
        order = sorted(count, key=lambda l: (count[l], l))
        self.rank = {l: i for i, l in enumerate(order)}
        self.ties = {l: [i for i, k in enumerate(labels[l]["kinds"]) if k in tie] for l in order}
        self.where = collections.defaultdict(list)
        self.by_var = []
        for i, items in enumerate(self.rows):
            by = collections.defaultdict(list)
            for j, (l, alts) in enumerate(items):
                self.where[l].append((i, j))
                for v in {alts[0][s] for s in self.ties[l]} | {alts[-1][s] for s in self.ties[l]}:
                    by[v].append(j)
            self.by_var.append(by)
        self.decl = [r["decl"] for r in self.src]

    def support(self, places):
        return len({self.decl[i] for i, _, _ in places})

    def extensions(self, places):
        """All hypotheses that can be added, as (label, slots) with the variables numbered as in the place, and where."""
        out = collections.defaultdict(list)
        for i, js, vs in places:
            pos = {v: n for n, v in enumerate(vs)}
            by, items = self.by_var[i], self.rows[i]
            for j in {j for v in vs if v in by for j in by[v]}:
                if j in js:
                    continue
                l, alts = items[j]
                forms = []
                for a in alts:
                    new, slots = [], []
                    for v in a:
                        if v in pos:
                            slots.append(pos[v])
                        else:
                            if v not in new:
                                new.append(v)
                            slots.append(-1 - new.index(v))
                    forms.append((tuple(slots), tuple(new)))
                best = max(s for s, _ in forms)
                for s, new in forms:
                    if s == best:
                        out[l, s].append((i, js | {j}, vs + new))
        return out

    def trim(self, places):
        """At most `max_places` places in one statement, and each only once."""
        n, seen, out = collections.Counter(), set(), []
        for p in places:
            if (p[0], p[1], p[2]) not in seen and n[p[0]] < self.max_places:
                seen.add(p)
                n[p[0]] += 1
                out.append(p)
        return out

    def items_at(self, place):
        i, js, _ = place
        return [self.rows[i][j] for j in sorted(js)]

    def from_root(self, root):
        """The closed bundles whose rarest label is `root`."""
        places = []
        for i, j in self.where[root]:
            for a in self.rows[i][j][1]:
                places.append((i, frozenset([j]), tuple(dict.fromkeys(a))))
        found, seen, todo = [], set(), [self.trim(places)]
        while todo:
            places = todo.pop()
            sup = self.support(places)
            if sup < self.min_support:
                continue
            while True:
                exts = {k: v for k, v in self.extensions(places).items() if len(v) >= self.min_support}
                full = next((k for k in sorted(exts) if self.support(exts[k]) == sup), None)
                if full is None:
                    break
                places = self.trim(exts[full])
            items = self.items_at(places[0])
            if min(self.rank[l] for l, _ in items) < self.rank[root]:
                continue
            key = shape_key(items)
            if key in seen:
                continue
            seen.add(key)
            if len(items) >= 2:
                found.append((key, places))
            for (l, _), ps in exts.items():
                if self.rank[l] >= self.rank[root]:
                    ps = self.trim(ps)
                    if self.support(ps) >= self.min_support and shape_key(self.items_at(ps[0])) not in seen:
                        todo.append(ps)
        return found

    def summary(self, key, places):
        """What the report needs of a bundle: where it occurs, and one place to print it from."""
        decls, files, steps = {}, set(), set()
        for i, js, _ in places:
            r = self.src[i]
            decls[r["decl"]] = decls.get(r["decl"], False) or not r["step"]
            files.add(r["module"])
            if r["step"]:
                steps.add(i)
        # print it from a statement with short names of variables, a theorem if there is one
        best = min(places, key=lambda p: (bool(self.src[p[0]]["step"]), len(self.rows[p[0]]), self.src[p[0]]["decl"]))
        return {"key": key, "size": key[0], "decls": sorted(decls), "stated": sum(decls.values()), "files": sorted(files),
                "steps": len(steps), "row": best[0], "items": self.items_at(best)}


_miner = None


def _work(root):
    return [_miner.summary(k, ps) for k, ps in _miner.from_root(root)]


def mine(miner, jobs=4):
    global _miner
    _miner = miner
    roots = sorted((l for l in miner.rank if len(miner.where[l]) >= miner.min_support), key=lambda l: -len(miner.where[l]))
    with multiprocessing.get_context("fork").Pool(jobs) as pool:
        return [b for bs in pool.imap_unordered(_work, roots, chunksize=4) for b in bs]
