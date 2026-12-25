#!/usr/bin/env python3
"""The naming tool against Mathlib's own names.

  lake exe paclib name-eval --every 8 --from K --out data/naming/K.jsonl Mathlib    (K = 0, 1, 2, 3)
  rank.py learn data/naming/*.jsonl    write Paclib/Tactic/Naming/Table.lean from the learning files
  rank.py dev   data/naming/*.jsonl    how often the tool agrees with Mathlib on the learning files
  rank.py test  data/naming/*.jsonl    the same on the files kept aside

Every theorem of one Mathlib file is on the same side. A fifth of the files is kept aside; they are
used neither for the table nor while working on the word and form rules.

A suggestion agrees if it is Mathlib's name, up to primes at the end. For a name that hangs from the
predicate of a hypothesis (`Continuous.add`) the whole name has to be right; for any other, the
namespace is not compared, because the tool does not suggest one.
"""
import collections
import hashlib
import json
import pathlib
import sys

TABLE = pathlib.Path(__file__).resolve().parents[2] / "Paclib/Tactic/Naming/Table.lean"
HEAD = """/-!
# Naming: how often Mathlib uses each form of name

Written by `scripts/naming/rank.py learn`; do not edit by hand. Each line is a shape of statement
(`Shape.levels`), then `form:used:possible` for each form of name.
-/

namespace Paclib.Naming

/-- The counts, read by `Paclib.Tactic.Naming.Rank`. -/
def tableText : String := "\\
"""
MIN = 50  # a line of the table needs this many theorems


def kept_aside(mod):
    return int(hashlib.md5(mod.encode()).hexdigest(), 16) % 5 == 0


def load(files, aside):
    for f in files:
        with open(f) as h:
            for line in h:
                r = json.loads(line)
                if kept_aside(r["mod"]) == aside:
                    yield r


def agrees(r):
    """For each candidate (form, predicate, base): is it Mathlib's name?"""
    name = r["name"].rstrip("'")
    pre, _, last = name.rpartition(".")
    preds = {ns for _, ns, _ in r["cands"] if ns}
    return [name == ns + "." + b if ns else (b == last and pre not in preds) for _, ns, b in r["cands"]]


def levels(shape):
    """The shape, from exact to coarse. The same as `Shape.levels` in Rank.lean."""
    rel, l, r, h, d, law = shape
    any_law = "-" if law == "-" else "law"
    return [f"A {rel} {l} {r} {h} {d} {law}", f"B {rel} {min(h, 1)} {law}",
            f"C {rel} {min(h, 1)} {d} {any_law}", f"D {min(h, 1)} {d} {any_law}", "E"]


def learn(files):
    t = collections.defaultdict(lambda: collections.defaultdict(lambda: [0, 0]))
    n = 0
    for r in load(files, False):
        n += 1
        good = {c[0] for c, g in zip(r["cands"], agrees(r)) if g}
        for f in {c[0] for c in r["cands"]}:
            for k in levels(r["shape"]):
                t[k][f][0] += f in good
                t[k][f][1] += 1
    out = []
    for k in sorted(t):
        es = [f"{f}:{a}:{m}" for f, (a, m) in sorted(t[k].items()) if m >= MIN]
        if es:
            out.append(k + "\t" + " ".join(es))
    TABLE.write_text(HEAD + "\n".join(out) + '\n"\n\nend Paclib.Naming\n')
    print(f"{n} theorems, {len(out)} shapes, {TABLE.stat().st_size // 1024} KB")


def measure(files, aside):
    n = 0
    top = collections.Counter()
    words = 0.0
    rel = collections.defaultdict(lambda: [0, 0, 0])
    for r in load(files, aside):
        n += 1
        # the candidates are in the tool's order; a name may be listed under several forms
        seen, order = set(), []
        for (f, ns, b), g in zip(r["cands"], agrees(r)):
            if (ns, b) not in seen:
                seen.add((ns, b))
                order.append((ns, b, g))
        at = next((i for i, x in enumerate(order) if x[2]), None)
        e = rel[r["shape"][0].split("_")[0]]
        e[0] += 1
        if at is not None:
            top["listed at all"] += 1
            for k in (1, 3, 5):
                top[f"in the first {k}"] += at < k
            e[1] += at < 1
            e[2] += at < 5
        if order:
            ns, b, _ = order[0]
            a = collections.Counter(b.split("_"))
            c = collections.Counter(r["name"].rstrip("'").rpartition(".")[2].split("_"))
            words += 2 * sum((a & c).values()) / (sum(a.values()) + sum(c.values()))
    print(f"{n} theorems")
    for k in ("in the first 1", "in the first 3", "in the first 5", "listed at all"):
        print(f"  Mathlib's name {k}: {100 * top[k] / n:.1f}%")
    print(f"  words the first suggestion shares with Mathlib's name (F1): {100 * words / n:.1f}%")
    print("  by conclusion: theorems, first, first 5")
    for k, (m, a, b) in sorted(rel.items(), key=lambda x: -x[1][0])[:12]:
        print(f"    {k:8} {m:6} {100 * a / m:5.1f}% {100 * b / m:5.1f}%")


if __name__ == "__main__":
    if len(sys.argv) < 3 or sys.argv[1] not in ("learn", "dev", "test"):
        sys.exit(__doc__)
    if sys.argv[1] == "learn":
        learn(sys.argv[2:])
    else:
        measure(sys.argv[2:], sys.argv[1] == "test")
