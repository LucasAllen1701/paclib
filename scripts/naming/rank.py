#!/usr/bin/env python3
"""The naming tool against names that people chose.

  lake exe paclib name-eval --every 8 --from K --out data/naming/K.jsonl Mathlib            (K = 0, 1)
  lake exe paclib name-eval --space --every 8 --from K --out data/naming/K.jsonl Mathlib    (K = 4, 5)
  lake exe paclib name-eval --root Paclib --out data/naming/paclib.jsonl MODULE...

  rank.py modules                      the modules of paclib with lemmas, for the last command
  rank.py learn data/naming/*.jsonl    write Paclib/Tactic/Naming/Table.lean from the learning files (needs numpy and scipy)
  rank.py dev   data/naming/*.jsonl    how often the tool agrees with Mathlib on the learning files
  rank.py test  data/naming/*.jsonl    the same on the files kept aside
  rank.py check data/naming/*.jsonl    does this script order the names as the tool does?
  rank.py paclib data/naming/paclib.jsonl [NAMES]    how often the tool gives paclib's lemmas their name (those listed in the file NAMES)

Every theorem of one Mathlib file is on the same side. A fifth of the files is kept aside; they are
used neither for the table nor while working on the word and form rules.

With `--space` the tool is told the namespace of the theorem, as it is for a lemma of paclib. `learn` needs files of both kinds.

A suggestion agrees if it is Mathlib's name, up to primes at the end. For a name that hangs from the
predicate of a hypothesis (`Continuous.add`) the whole name has to be right; for any other, the
namespace is not compared, because the tool does not suggest one.
"""
import collections
import functools
import hashlib
import json
import math
import pathlib
import re
import sys

TABLE = pathlib.Path(__file__).resolve().parents[2] / "Paclib/Tactic/Naming/Table.lean"
HEAD = """/-!
# Naming: the weights of the marks

Written by `scripts/naming/rank.py learn`; do not edit by hand. Each line is a weight, in tenths, and the marks that have it
(`formMarks` and `nameMarks` in `Rank.lean`). A mark that begins with `$` counts only for paclib's own names.
-/

namespace Paclib.Naming

/-- The weights, read by `Paclib.Tactic.Naming.Rank`. -/
def tableText : String := "\\
"""
MIN = 100  # a mark needs this many names in the learning files to get a weight
MIN_HOUSE = 3  # the same for paclib's own weights
SPREAD, SPREAD_HOUSE = 3, 10  # how strongly the weights are held near 0
HOUSE = 3  # how much one of paclib's names counts, against one of Mathlib's

# The same as `closedWords` in Rank.lean.
CLOSED = set("""add sub mul div mod pow sq smul nsmul zsmul zpow rpow neg inv eq ne iff le lt ge gt dvd mem notMem subset ssubset
  union inter sup inf max min and or not exists forall zero one two coe map comp true false
  of const apply def congr self left right pos nonneg card sum prod univ fun id pi setOf""".split())
HOUSE_MARKS = {"c", "cl", "o2", "w", "L", "l", "k", "m", "n", "bo", "i", "xl", "xr", "x", "hi", "ho", "hn", "hc"}  # `houseMarks` in Rank.lean


def kept_aside(mod):
    return int(hashlib.md5(mod.encode()).hexdigest(), 16) % 5 == 0


def load(files, aside=None):
    for f in files:
        with open(f) as h:
            for line in h:
                r = json.loads(line)
                if aside is None or kept_aside(r["mod"]) == aside:
                    yield r


def agrees(r):
    """For each candidate (form, predicate, base): is it Mathlib's name?"""
    name = r["name"].rstrip("'")
    pre, _, last = name.rpartition(".")
    preds = {ns for _, ns, _ in r["cands"] if ns}
    return [name == ns + "." + b if ns else (b == last and (r["space"] or pre not in preds)) for _, ns, b in r["cands"]]


# --- the marks: the same as in Rank.lean ---


def decap(s):
    out = ""
    for i, c in enumerate(s):
        if i + 1 < len(s) and (not c.isupper() or (i > 0 and s[i + 1].islower())):
            return out + s[i:]
        out += c.lower()
    return out


def split_form(form):
    m = re.fullmatch(r"((?:s:|c:|n:|r:|~)*)(P\.|L\.|\.)?(.*?)(_of.*)?", form)
    return m[1], m[2] or "-", m[3], m[4] or ""


@functools.lru_cache(None)
def form_marks(form, shape):
    rel, l, r, h, d, law = shape
    m, ns, core, hyps = split_form(form)
    any_law = "-" if law == "-" else "law"
    return [f"B {form} {rel} {min(h, 1)} {law}", f"C {form} {rel} {min(h, 1)} {d} {any_law}",
            f"c {ns}{core} {rel} {l} {r}", f"cl {core} {rel} {law}",
            f"o {ns} {hyps} {h} {d} {rel}", f"o2 {hyps} {h}",
            f"m {m} {rel}", f"m2 {m} {core}", f"n {ns} {d} {rel}"]


def name_marks(shape, sides, hyps, cls, space, ns, base):
    rel, h = shape[0], shape[3]
    ws = base.split("_")
    n = min(len(ws), 10)
    out = [f"w {n}", f"w {n} {rel}", f"L {min(len(base) // 10, 6)}"]
    if ws[-1] in CLOSED:
        out += [f"l {ws[-1]}", f"l {ws[-1]} {rel}"]
    if ws[0] in CLOSED:
        out.append(f"i {ws[0]}")
    out.append(f"k {min(ws.count('of'), 3)} {h}")
    if any(a == b for a, b in zip(ws, ws[1:])):
        out.append("dup")
    if "of" in ws[1:] and ws[0] != "of" and ws[ws.index("of") - 1] in CLOSED:
        out.append(f"bo {ws[ws.index('of') - 1]}")
    own = {decap(ns.rpartition(".")[2])} if ns else set()
    j = ws.index("of") if "of" in ws else len(ws)
    said, given = own.union(ws[:j]), own.union(ws[j + 1:])
    xl, xr = (min(len(set(side) - said), 3) for side in sides)
    out += [f"xl {xl} {rel}", f"xr {xr} {rel} {shape[1]}", f"x {xl} {xr}"]
    into = [not given.isdisjoint(hw) for _, hw in hyps]
    out += [f"{'hi' if a else 'ho'} {kind}" for a, (kind, _) in zip(into, hyps)]
    out.append(f"hn {min(into.count(False), 3)} {rel}")
    if cls and cls in given:
        out.append(f"hc {cls}")
    if space is None:
        return out
    same = space != "" and ("." + ns).endswith("." + space)
    out.append(("h same" if same else "h diff") if ns else "h none" if space else "h root")
    w = decap(space.rpartition(".")[2])
    if w and w in ws:
        out.append("h rep." if same else "h rep first" if ws[0] == w else "h rep")
    return out


def marks(r):
    """The marks of each candidate."""
    shape = tuple(r["shape"])
    space = None
    if r["space"]:
        space = r["name"].rpartition(".")[0]
        if r["house"]:
            space = space.partition(".")[2]
    names = {}
    for form, ns, base in r["cands"]:
        if (ns, base) not in names:
            names[ns, base] = name_marks(shape, r["sides"], r["hyps"], r["cls"], space, ns, base)
        ms = form_marks(form, shape) + names[ns, base]
        yield ms + ["$" + m for m in ms if m.split(" ")[0] in HOUSE_MARKS] if r["house"] else ms


# --- learning ---


def shared(a, b):
    """The words two names share (F1, order ignored)."""
    a, b = collections.Counter(a.split("_")), collections.Counter(b.split("_"))
    return 2 * sum((a & b).values()) / (sum(a.values()) + sum(b.values()))


def goal(r):
    """The candidates that should come first. If the name of a lemma of paclib is not among them, the most similar ones."""
    good = agrees(r)
    if any(good) or not r["house"]:
        return good
    pre, _, last = r["name"].rpartition(".")
    like = [shared(b, last) * (0.6 if ns and not pre.endswith(ns) else 1) for _, ns, b in r["cands"]]
    top = max(like, default=0)
    return [top >= 0.6 and x > top - 1e-9 for x in like]


def fit(rows):
    """Weights under which the names that people chose are most likely: the likelihood of a name is the sum, over its forms, of the
    exponential of the sum of its weights, divided by the same for all candidates."""
    import numpy as np
    import scipy.optimize
    import scipy.sparse as sp
    ids, at, ends, first, good, count = {}, [], [0], [0], [], []
    for r in rows:
        g = goal(r)
        if not any(g):
            continue
        for ms in marks(r):
            at += [ids.setdefault(m, len(ids)) for m in ms]
            ends.append(len(at))
        good += g
        first.append(len(good))
        count.append(HOUSE if r["house"] else 1)
    x = sp.csr_matrix((np.ones(len(at)), at, ends), shape=(len(good), len(ids)))
    names, house = np.array(list(ids)), np.array([m[0] == "$" for m in ids])
    keep = np.asarray(x.sum(0)).ravel() >= np.where(house, MIN_HOUSE, MIN)
    x, names, house = x[:, keep], names[keep], house[keep]
    xt, good, count, first = x.T.tocsr(), np.array(good), np.array(count), np.array(first)
    size, spread = np.diff(first), np.where(house, SPREAD_HOUSE, SPREAD)

    def total(s):
        """For each theorem the logarithm of the sum of `exp s`, and each candidate's part of it."""
        top = np.repeat(np.maximum.reduceat(s, first[:-1]), size)
        e = np.exp(s - top)
        t = np.add.reduceat(e, first[:-1])
        return np.log(t) + top[first[:-1]], e / np.repeat(t, size)

    def loss(w):
        s = x @ w
        (every, p), (right, q) = total(s), total(np.where(good, s, -1e6))
        return ((count * (every - right)).sum() + (spread * w * w).sum() / 2,
                xt @ (np.repeat(count, size) * (p - np.where(good, q, 0))) + spread * w)

    w = scipy.optimize.minimize(loss, np.zeros(len(names)), jac=True, method="L-BFGS-B", options={"maxiter": 150}).x
    return len(count), {str(m): round(10 * v) / 10 for m, v in zip(names, w) if round(10 * v)}


def learn(files):
    n, table = fit(r for r in load(files) if r["house"] or not kept_aside(r["mod"]))
    by = collections.defaultdict(list)
    for m, v in table.items():
        by[round(10 * v)].append(m.replace("\\", "\\\\").replace('"', '\\"'))
    TABLE.write_text(HEAD + "\n".join(f"{v}\t{'|'.join(sorted(by[v]))}" for v in sorted(by)) + '\n"\n\nend Paclib.Naming\n')
    print(f"{n} theorems, {len(table)} weights, {TABLE.stat().st_size // 1024} KB")


# --- measuring ---


def read_table():
    text = TABLE.read_text().split('"\\\n')[1].split('\n"\n')[0].replace('\\"', '"').replace("\\\\", "\\")
    return {m: int(v) / 10 for v, _, ms in (line.partition("\t") for line in text.split("\n")) for m in ms.split("|")}


def scores(r, table):
    score = collections.defaultdict(float)
    for (_, ns, b), ms in zip(r["cands"], marks(r)):
        score[ns, b] += math.exp(sum(table.get(m, 0) for m in ms))
    return score


def check(files):
    table = read_table()
    n = bad = 0
    for r in load(files):
        score = scores(r, table)
        order = list(dict.fromkeys((ns, b) for _, ns, b in r["cands"]))
        n += 1
        bad += any(score[a] < score[b] * (1 - 1e-6) for a, b in zip(order, order[1:]))
    print(f"{n} theorems, {bad} in another order")
    sys.exit(bad > 0)


def report(n, top, words):
    for k in ("in the first 1", "in the first 3", "in the first 5", "listed at all"):
        print(f"  the name {k}: {100 * top[k] / n:.1f}%")
    print(f"  words the first suggestion shares with the name (F1): {100 * words / n:.1f}%")


def measure(rows):
    n = 0
    top = collections.Counter()
    words = 0.0
    rel = collections.defaultdict(lambda: [0, 0, 0])
    for r in rows:
        n += 1
        # the candidates are in the tool's order; a name may be listed under several forms
        order = {}
        for (_, ns, b), g in zip(r["cands"], agrees(r)):
            order[ns, b] = order.get((ns, b)) or g
        at = next((i for i, g in enumerate(order.values()) if g), None)
        e = rel[r["shape"][0].split("_")[0]]
        e[0] += 1
        if at is not None:
            top["listed at all"] += 1
            for k in (1, 3, 5):
                top[f"in the first {k}"] += at < k
            e[1] += at < 1
            e[2] += at < 5
        if order:
            words += shared(next(iter(order))[1], r["name"].rstrip("'").rpartition(".")[2])
    print(f"{n} theorems")
    report(n, top, words)
    print("  by conclusion: theorems, first, first 5")
    for k, (m, a, b) in sorted(rel.items(), key=lambda x: -x[1][0])[:12]:
        print(f"    {k:8} {m:6} {100 * a / m:5.1f}% {100 * b / m:5.1f}%")


def paclib(file, names=None):
    """`lemmaNames`, the names that are free and short enough, against the names that the lemmas have."""
    only = names and set(pathlib.Path(names).read_text().split())
    n, top, words = 0, collections.Counter(), 0.0
    for r in load([file]):
        if only and r["name"] not in only:
            continue
        n += 1
        got = r["lemma"]
        for k in (1, 3, 5):
            top[f"in the first {k}"] += r["name"] in got[:k]
        top["listed at all"] += r["name"] in got
        if got:
            words += shared(got[0].rpartition(".")[2], r["name"].rpartition(".")[2])
    print(f"{n} lemmas")
    report(n, top, words)


def modules():
    """The modules of the library `Lemmas`: everything in a folder of `Paclib/` but the tools."""
    root = TABLE.parents[3]
    for f in sorted((root / "Paclib").glob("*/**/*.lean")):
        m = f.relative_to(root).with_suffix("").parts
        if m[1] != "Tactic":
            print(".".join(m))


if __name__ == "__main__":
    if sys.argv[1:] == ["modules"]:
        sys.exit(modules())
    if len(sys.argv) < 3 or sys.argv[1] not in ("learn", "dev", "test", "check", "paclib"):
        sys.exit(__doc__)
    how, files = sys.argv[1], sys.argv[2:]
    if how == "learn":
        learn(files)
    elif how == "check":
        check(files)
    elif how == "paclib":
        paclib(*files)
    else:
        rows = [r for r in load(files, how == "test") if not r["house"]]
        for space in (False, True):
            if any(r["space"] == space for r in rows):
                print("The namespace is", "known:" if space else "not known:", end=" ")
                measure(r for r in rows if r["space"] == space)
