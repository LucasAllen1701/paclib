#!/usr/bin/env python3
"""List the sets of hypotheses that come up most in theorems and in the steps of their proofs (SPEC §9.2, "Bundles").

usage: run.py read --out FILE [--steps] [--twins FILE] [--package DIR] [--jobs J] MODULE_PREFIX...
       run.py families [--min N] [--files N] [--size K] [--package DIR] [--jobs J] [--out FILE.md] FILE
       run.py list [--min N] [--top N] [--classes] [--theorems] [--files N] [--out FILE.md] FILE...

`read` takes the hypotheses out of a build. Build the modules first; `lake build Lemmas paclib` for paclib. `--package` is the
folder of another project, such as `.lake/corpora/tauceti`. `--twins` is the output of `scripts/gen/Twins.lean`: the additive
forms that `to_additive` made are left out.

`list` counts, and can take several files at once. A bundle counts once for each theorem, however many steps of its proof
have it. The list is sorted by the number of hypotheses that the theorems would lose if a structure stood for the bundle. Nothing is
written into any Lean file.

`families` takes the bundles of `list` and asks for each whether some of its variables play the same role, so that it is a family of any
size (`Paclib/Tactic/Families.lean`). It needs the build that `read` took FILE from, and Lean checks every answer.

  python3 scripts/bundles/run.py read --steps --out /tmp/paclib.jsonl Paclib
  python3 scripts/bundles/run.py list /tmp/paclib.jsonl
  python3 scripts/bundles/run.py families /tmp/paclib.jsonl
"""
import argparse, collections, json, os, pathlib, re, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import mine


def modules(package, prefixes):
    """The built modules under the prefixes. The tools of paclib are not mathematics."""
    out = []
    for lib in (package / ".lake/build/lib/lean", ROOT / ".lake/packages/mathlib/.lake/build/lib/lean"):
        for p in prefixes:
            for f in [lib / (p.replace(".", "/") + ".olean"), *(lib / p.replace(".", "/")).rglob("*.olean")]:
                m = ".".join(f.relative_to(lib).with_suffix("").parts)
                if f.exists() and not re.match(r"Paclib(\.Basic|\.Tactic(\..*)?)?$", m):
                    out.append(m)
    return sorted(set(out))


def read(a):
    package = pathlib.Path(a.package).resolve()
    mods = ["Mathlib"] if all(p.split(".")[0] == "Mathlib" for p in a.prefixes) else modules(package, a.prefixes)
    if not mods:
        sys.exit("nothing is built under " + ", ".join(a.prefixes))
    cmd = ["lake", "env", str(ROOT / ".lake/build/bin/paclib"), "bundles", "--out", str(pathlib.Path(a.out).resolve()),
           "--jobs", str(a.jobs)]
    cmd += ["--steps"] if a.steps else []
    cmd += ["--twins", str(pathlib.Path(a.twins).resolve())] if a.twins else []
    for m in dict.fromkeys(mods + ["Mathlib"]):
        cmd += ["--root", m]
    sys.exit(subprocess.run(cmd + a.prefixes, cwd=package).returncode)


def load_all(paths):
    """Several files as one: the same hypothesis has the same `key` in each."""
    labels, rows, names, ids, infos = {}, [], [], {}, []
    for path in paths:
        ls, rs, info = mine.load(path)
        infos.append(info)
        new = {}
        for l, r in ls.items():
            new[l] = ids.setdefault(r["key"], len(ids))
            labels.setdefault(new[l], r)
        for r in rs:
            r["items"] = [[new[it[0]], *it[1:]] for it in r["items"]]
            (rows if r["kind"] in ("theorem", "step") else names).append(r)
    # every file lists the structures and definitions of Mathlib
    return labels, rows, list({r["decl"]: r for r in names}.values()), infos


def alternatives(item):
    return [tuple(a) for a in item[1:]]


def embeds(small, big):
    """Is the set of items `small` a part of `big`, up to renaming variables?"""
    by = collections.defaultdict(list)
    for l, alts in big:
        by[l].append(alts)
    small = sorted(small, key=lambda it: len(by[it[0]]))

    def go(i, sub, used):
        if i == len(small):
            return True
        l, alts = small[i]
        for j, targets in enumerate(by[l]):
            if (l, j) in used:
                continue
            for t in targets:
                new, back = dict(sub), {v: k for k, v in sub.items()}
                if all(new.setdefault(x, y) == y and back.setdefault(y, x) == x for x, y in zip(alts[0], t)):
                    if go(i + 1, new, used | {(l, j)}):
                        return True
        return False

    return go(0, {}, frozenset())


class Names:
    """The structures and definitions that state several hypotheses at once."""

    def __init__(self, labels, rows, classes):
        self.rows, self.by = [], collections.defaultdict(set)
        for r in rows:
            items = [(it[0], alternatives(it)) for it in r["items"] if labels[it[0]]["class"] == classes]
            for l, _ in items:
                self.by[l].add(len(self.rows))
            self.rows.append((r, items))

    def find(self, bundle):
        """Those that say exactly this, and those that say more."""
        cand = set.intersection(*(self.by[l] for l, _ in bundle))
        same, more = [], []
        for i in cand:
            r, items = self.rows[i]
            if embeds(bundle, items):
                # data that no hypothesis is about is something more
                whole = len(items) == len(bundle) and set(r["data"]) <= {v for _, alts in items for v in alts[0]}
                (same if whole else more).append((len(items), r["decl"]))
        return [d for _, d in sorted(same)], [d for _, d in sorted(more)]


def short(s, n=140):
    """Without namespaces (the variables are still `xq0qx`, so `F.Additive` keeps its `F`)."""
    s = s.replace("_root_.", "")
    s = re.sub(r"\b(IsOpen|IsClosed|Continuous)\[[^\]]*(?:inst✝|toTopologicalSpace)[^\]]*\]", r"\1", s)
    s = re.sub(r"(?<![\w.])(?:[A-Z]\w*\.)+(?=[A-Za-z])", "", s)
    return s if len(s) <= n else s[:n] + " …"


def fill(s, args, names):
    return re.sub(r"xq(\d+)qx", lambda g: names[args[int(g[1])]], s)


def text(miner, labels, b):
    """The variables that stand for terms, with their types, and the hypotheses, as one statement has them."""
    names = miner.src[b["row"]]["names"]
    hyps, about = [], {}
    for l, alts in b["items"]:
        hyps.append(fill(short(labels[l]["text"]), alts[0], names))
        for v, k, t in zip(alts[0], labels[l]["kinds"], labels[l]["types"]):
            if k == "x":
                about[v] = fill(short(t, 60), alts[0], names)
    by_type = collections.defaultdict(list)
    for v in sorted(about):
        by_type[about[v]].append(names[v])
    return [f"({' '.join(vs)} : {t})" for t, vs in by_type.items()], hyps


def saved(b):
    """How many hypotheses the theorems lose when a structure stands for the bundle."""
    return (b["size"] - 1) * len(b["decls"])


def fold(bundles):
    """Bundles with half of their hypotheses and half of their theorems in common are variants of one. `bundles` is sorted, and
    the first of each family stands for it."""
    out, by = [], collections.defaultdict(list)
    for b in bundles:
        shared = collections.Counter(i for d in b["decls"] for i in by[d])
        ls = collections.Counter(l for l, _ in b["items"])
        for i, n in shared.most_common():
            o = out[i]
            common = sum((ls & collections.Counter(l for l, _ in o["items"])).values())
            if 2 * n >= len(b["decls"]) and 2 * common >= min(b["size"], o["size"]):
                o["variants"].append(b)
                break
        else:
            b["variants"] = []
            for d in b["decls"]:
                by[d].append(len(out))
            out.append(b)
    return out


def table(miner, labels, names, bundles, top):
    lines = ["| | Theorems | Files | Steps | Variables and hypotheses | Has a name | For example |", "|---|---|---|---|---|---|---|"]
    for i, b in enumerate(bundles[:top], 1):
        same, more = names.find(b["items"])
        name = f"`{same[0]}`" if same else f"in `{more[0]}`" if more else ""
        about, hyps = text(miner, labels, b)
        cell = " ".join(f"`{t}`" for t in about) + ("<br>" if about else "") + ", ".join(f"`{t}`" for t in hyps)
        if all(labels[l]["inst"] for l, _ in b["items"]):
            cell += " (classes)"
        lines.append(f"| {i} | {len(b['decls'])} | {len(b['files'])} | {b['steps']} | {cell} | {name} | `{b['example']}` |".replace("\n", " "))
    return lines


def report(a):
    labels, rows, named, infos = load_all(a.files_in)
    if a.theorems:
        rows = [r for r in rows if r["kind"] == "theorem"]
    m = mine.Miner(labels, rows, classes=a.classes, min_support=a.min)
    found = mine.mine(m, a.jobs)
    found = [b for b in found if len(b["files"]) >= a.files]
    for b in found:
        b["example"] = re.sub(r"^_private\..*?\.0\.", "", m.src[b["row"]]["decl"])
    found.sort(key=lambda b: (-saved(b), -len(b["decls"]), b["example"], b["key"]))
    names = Names(labels, named, a.classes)
    total = sum(i.get("theorems", 0) for i in infos), sum(i.get("steps", 0) for i in infos)
    lines = [f"{total[0]:,} theorems and {total[1]:,} steps. {len(found):,} bundles are in at least {a.min} theorems"
             + (f" and {a.files} files" if a.files > 1 else "") + ".", ""]
    for title, bs in (("Three or more hypotheses", [b for b in found if b["size"] >= 3]),
                      ("Two hypotheses", [b for b in found if b["size"] == 2])):
        groups = fold(bs)
        lines += [f"**{title}** ({len(bs):,}, or {len(groups):,} without variants)", ""]
        lines += table(m, labels, names, groups, a.top) + [""]
    if a.out:
        pathlib.Path(a.out).write_text("\n".join(lines))
    else:
        print("\n".join(lines))


def positions(miner, b):
    """Where the hypotheses of a bundle are in the list of the theorem it is printed from."""
    left, out = list(enumerate(miner.src[b["row"]]["items"])), []
    for l, alts in b["items"]:
        k = next(k for k, (_, it) in enumerate(left) if it[0] == l and set(alternatives(it)) == set(alts))
        out.append(left.pop(k)[0])
    return sorted(out)


def lean_families(miner, bundles, package, jobs, extra=()):
    """What `paclib families` says of each bundle. A bundle that occurs only in steps of proofs has no statement to read it from."""
    todo = [{"id": i, "decl": miner.src[b["row"]]["decl"], "items": positions(miner, b)}
            for i, b in enumerate(bundles) if not miner.src[b["row"]]["step"]]
    roots = sorted({miner.src[bundles[t["id"]]["row"]]["module"] for t in todo})
    roots = [m for m in roots if m.split(".")[0] != "Mathlib"]

    def sh(cmd):
        return subprocess.run(["lake", "env", *cmd], cwd=package, check=True, capture_output=True, text=True).stdout.strip()

    with tempfile.TemporaryDirectory() as d:
        inp, out = pathlib.Path(d, "in.jsonl"), pathlib.Path(d, "out.jsonl")
        inp.write_text("".join(json.dumps(t) + "\n" for t in todo))
        # the project need not depend on paclib
        path = ":".join([sh(["printenv", "LEAN_PATH"]), str(ROOT / ".lake/build/lib/lean"), *extra])
        cmd = [str(ROOT / ".lake/build/bin/paclib"), "families", "--in", str(inp), "--out", str(out), "--jobs", str(jobs)]
        subprocess.run(cmd + [x for m in roots for x in ("--root", m)], cwd=package, check=True, env={**os.environ, "LEAN_PATH": path})
        return {r["id"]: r for r in map(json.loads, out.read_text().splitlines())}


def families(a):
    labels, rows, _, _ = load_all(a.files_in)
    m = mine.Miner(labels, rows, min_support=a.min)
    found = [b for b in mine.mine(m, a.jobs) if len(b["files"]) >= a.files and b["size"] >= a.size]
    found.sort(key=lambda b: (-saved(b), -len(b["decls"]), b["key"]))
    got = lean_families(m, found, pathlib.Path(a.package).resolve(), a.jobs)
    # bundles that give the same family stand together, the most used first
    groups = collections.defaultdict(list)
    for i, r in sorted(got.items()):
        if "key" in r:
            groups[r["key"]].append((found[i], r))
    order = sorted(groups.values(), key=lambda g: -len({d for b, _ in g for d in b["decls"]}))
    kinds = collections.Counter(r["cond"] for r in got.values() if "key" in r)
    lines = [f"{len(found):,} bundles, {len(found) - len(got):,} of them only in steps and not read. {sum(kinds.values()):,} are families: "
             + ", ".join(f"{n} {k}" for k, n in kinds.most_common()) + f". They give {len(order):,} different families. "
             + f"{sum('error' in r for r in got.values())} failed.", "",
             "| | Theorems | Files | Members | Pairs | Family | Follows | For example |", "|---|---|---|---|---|---|---|---|"]
    for i, g in enumerate(order, 1):
        r = g[0][1]
        decls, files = {d for b, _ in g for d in b["decls"]}, {f for b, _ in g for f in b["files"]}
        code = lambda xs: "<br>".join(f"`{x}`" for x in xs)
        lines.append(f"| {i} | {len(decls)} | {len(files)} | {', '.join(map(str, sorted({r['size'] for _, r in g})))} | {r['cond']} | "
                     f"`{' '.join(r['binders'])}`<br>{code(r['laws'])} | {code(r['implied'])} | "
                     f"{', '.join('`' + m.src[b['row']]['decl'] + '`' for b, _ in g[:3])} |".replace("\n", " "))
    text = "\n".join(lines) + "\n"
    pathlib.Path(a.out).write_text(text) if a.out else print(text)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("read")
    r.add_argument("--out", required=True)
    r.add_argument("--steps", action="store_true", help="also the steps of the proofs")
    r.add_argument("--twins")
    r.add_argument("--package", default=str(ROOT))
    r.add_argument("--jobs", type=int, default=4)
    r.add_argument("prefixes", nargs="+")
    l = sub.add_parser("list")
    l.add_argument("--min", type=int, default=3, help="the least number of declarations (3)")
    l.add_argument("--files", type=int, default=1, help="the least number of files (1)")
    l.add_argument("--top", type=int, default=25)
    l.add_argument("--classes", action="store_true", help="class assumptions such as [Group G], not hypotheses")
    l.add_argument("--theorems", action="store_true", help="leave out the steps")
    l.add_argument("--jobs", type=int, default=4)
    l.add_argument("--out")
    l.add_argument("files_in", nargs="+")
    f = sub.add_parser("families")
    f.add_argument("--min", type=int, default=3, help="the least number of declarations (3)")
    f.add_argument("--files", type=int, default=1, help="the least number of files (1)")
    f.add_argument("--size", type=int, default=2, help="the least number of hypotheses (2)")
    f.add_argument("--package", default=str(ROOT))
    f.add_argument("--jobs", type=int, default=4)
    f.add_argument("--out")
    f.add_argument("files_in", nargs=1)
    a = p.parse_args()
    {"read": read, "list": report, "families": families}[a.cmd](a)


if __name__ == "__main__":
    main()
