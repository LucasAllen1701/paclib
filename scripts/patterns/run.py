#!/usr/bin/env python3
"""List the shapes that come up most in proofs in H-form (SPEC §8.3, "Patterns census").

usage: run.py read --out FILE [--exclude PATH] [--jobs J] [-Dopt=v ...] PATH...
       run.py list [--min N] [--top N] [--files N] [--exact] [--full FILE.md] [--out FILE.md] FILE...

`read` checks Lean files again and writes the shape of every proof. Build them first; `lake build Lemmas paclib` for paclib. PATH is a file or
a folder.

`list` counts, and can take several files at once. A shape counts once for each theorem, however often its proof has it. The lists are sorted
by the number of moves (lemmas, tactics, constructors) that the proofs would lose if one lemma or tactic stood for the shape. A shape that
is a part of one higher up, or has one as a part, is left out of the tables if the two have half of their theorems in common; `--full` writes
the list with everything in it. `--exact` counts how many variables a `fun` names, and which lemmas a `rw` or `simp` has, as differences.
Nothing is written into any Lean file.

  python3 scripts/patterns/run.py read --out /tmp/paclib.jsonl --exclude Paclib/Tactic Paclib
  python3 scripts/patterns/run.py list /tmp/paclib.jsonl
"""
import argparse, collections, concurrent.futures, os, pathlib, re, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path[:0] = [str(pathlib.Path(__file__).resolve().parent)]
import mine

EXE = ".lake/build/bin/paclib"


def lean_files(paths, exclude):
    out = []
    for p in map(pathlib.Path, paths):
        if not p.exists():
            sys.exit(f"{p} does not exist")
        out += [p] if p.is_file() else sorted(p.rglob("*.lean"))
    skip = [pathlib.Path(e).resolve() for e in exclude]
    return [p for p in dict.fromkeys(out) if not any(e == q or e in q.parents for q in [p.resolve()] for e in skip)]


def read_one(path, out, opts, lean_path):
    """Read one file. (the file, an error or nothing)"""
    rel = os.path.relpath(path, ROOT)
    root = "." if not rel.startswith("..") else str(path.resolve().parent)
    mod = os.path.relpath(path, ROOT if root == "." else root)[:-5].replace(os.sep, ".")
    r = subprocess.run([EXE, "patterns", *opts, "--out", str(out), mod], cwd=ROOT, capture_output=True, text=True,
                       env={**os.environ, "LEAN_PATH": lean_path, "PACLIB_SOURCE_ROOT": root})
    return path, (r.stderr.strip()[-400:] or f"exit code {r.returncode}") if r.returncode else ""


def read(a, opts):
    files = [f for f in lean_files(a.paths, a.exclude) if re.search(r"\b(theorem|lemma)\b", f.read_text())]
    bad = 0
    lean_path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()
    with tempfile.TemporaryDirectory() as tmp, concurrent.futures.ThreadPoolExecutor(a.jobs) as ex, open(a.out, "w") as out:
        parts = [pathlib.Path(tmp) / f"{i}.jsonl" for i in range(len(files))]
        for (path, err), part in zip(ex.map(lambda p: read_one(*p, opts, lean_path), zip(files, parts)), parts):
            if err:
                print(f"{path}: {err}", flush=True)
                bad += 1
            else:
                out.write(part.read_text())
    _, infos = mine.load([a.out])
    for i in infos:
        if i["errors"]:
            print(f"{i['module']}: it does not compile ({i['errors']} errors)")
            bad += 1
    print(f"{sum(i['theorems'] for i in infos)} theorems in {len(infos)} files" + (f"; {bad} files with an error" if bad else ""))
    sys.exit(1 if bad else 0)


# ---- the list

# Lemmas of logic and order: how facts are put together, and not what they are about
LOGIC = re.compile(r"(And|Or|Iff|Eq|HEq|Ne|Exists|Not|False|True|Classical|Function|Subtype|Decidable|LE|LT|GE|GT|Preorder|PartialOrder)\..*|"
                   r"(id|rfl|le_rfl|funext|propext|absurd|mt|trivial|em|dvd_trans|dvd_antisymm|dvd_rfl|apply_ite|iff_of_\w+|forall_congr'?|exists_congr)|"
                   r"(congr|not|le|lt|ge|gt|ne|eq|imp|and|or|iff|min|max)(Arg|Fun|\d?_\w+)'*")
# lemmas that are named like these and are about something else
SUBJECT = re.compile(r"(le|lt|eq|ne)_\w*(mul|add|sub|div|pow|sum|prod|neg|inv|one|zero|two|succ|pred|card|top|bot|sup|inf)\w*")

FAMILIES = [
    ("Introduce variables and hypotheses", r"fun … ↦ %e|fun ⟨.*|fun rfl.*", "`fun h ↦ _`"),
    ("Build a pair, an equivalence or an existence", r"⟨.*", "`⟨_, _⟩`, `⟨x, _⟩`"),
    ("Rewrite", r"(rw|rwa|erw|grw|simp_rw|nth_rw|conv\w*)\b.*‖t|.*▸.*|congrArg.*|congrFun.*", "`rw […]`, `h ▸ _`, `congrArg f _`"),
    ("Simplify", r"(simp|simpa|simp_all|dsimp|norm_num|norm_cast|push_cast|exact_mod_cast|field_simp|ring|ring_nf|abel)\b.*‖t", "`simp`, `simpa using _`, `ring`"),
    ("Use an equivalence", r"Iff\.(mp|mpr)\b.*", "`foo.1 _`, `foo.2 _`"),
    ("Take a pair or an existence apart", r"obtain ⟨.*|And\.(left|right)\b.*|Exists\.(elim|imp|choose\w*)\b.*|choose.*|fun ⟨.*", "`obtain ⟨x, h⟩ := _`"),
    ("Chain two relations", r"(\w+\.)*(\w+_)?trans(_\w+)?( %a)+|(\w+\.)*(le|lt)_of_(le|lt|eq)_of_(le|lt|eq|ne)'?( %a)+|calc.*|HEq\.trans.*", "`h.trans _`, `lt_of_le_of_lt _ _`, `calc`"),
    ("Split into cases", r"(by_cases|cases|split_ifs|match|rcases)\b.*|Or\.(elim|imp|rec|resolve\w*)\b.*|fun \|.*|.*lt_trichotomy.*", "`by_cases`, `rcases _ with h \\| h`"),
    ("Turn a relation round", r"(\w+\.)*symm %a|symm;.*|(ne|eq)_comm.*", "`h.symm`"),
    ("Close by a decision procedure", r"(omega|lia|linarith|nlinarith|positivity|grind|decide|tauto|fun_prop|gcongr|bound|aesop|linear_combination|interval_cases)\b.*‖t", "`omega`, `linarith`"),
    ("Check at every point", r"(ext|funext)\b.*|(\w+\.)+ext %a", "`ext x`, `funext fun x ↦ _`"),
    ("Induction", r"induction\b.*|(\w+\.)*\w*induction_on\w* .*|\w+\.rec .*", "`induction n with …`"),
    ("Argue by contradiction", r"by_contra.*|contrapose.*|absurd .*|mt .*|not_\w+ .*|Not\.\w+.*|False\.elim.*|Classical\.not_not", "`by_contra h`"),
    ("Two inequalities or inclusions", r"(\w+\.)*(\w+_)?antisymm'?( %a)+", "`le_antisymm _ _`"),
]


def general(p):
    """Is the shape made of tactics, logic and order alone?"""
    for n in mine.nodes(p["tree"]):
        l = n[0]
        if l in mine.LEAVES or mine.is_tactic(n) or l.startswith(("fun", "⟨", "calc", "match", "have", "let", "%a")) or l[:2] == "_ ":
            continue
        name = l.split(" ")[0]
        if not LOGIC.fullmatch(name) or SUBJECT.fullmatch(name):
            return False
    return True


def saved(p):
    return (p["size"] - 1) * len(p["decls"])


def distinct(ps):
    """Without the shapes that are nearly one higher up."""
    out = []
    for p in ps:
        d = set(p["decls"])
        if not any(2 * len(d & set(q["decls"])) >= max(len(d), len(q["decls"])) and
                   (mine.occurs(p["tree"], q["tree"]) or mine.occurs(q["tree"], p["tree"])) for q in out):
            out.append(p)
    return out


def code(s):
    return "`" + s.replace("|", "\\|").removeprefix("exact ") + "`"


def table(ps, rows, top):
    out = ["| | Theorems | Files | Moves | Shape | For example |", "|---|---|---|---|---|---|"]
    for i, p in enumerate(ps[:top], 1):
        e = rows[p["example"]]
        out.append(f"| {i} | {len(p['decls'])} | {len(p['files'])} | {p['size']} | {code(p['text'])} | `{e['decl']}`" +
                   (f", `{e['step']}`" if e["step"] else "") + " |")
    return out


def first_moves(rows):
    """What the proofs that come after the steps start with, by family."""
    goals = [r for r in rows if r["kind"] == "goal"]
    fam, done, eg = collections.Counter(), collections.Counter(), {}
    for r in goals:
        f = next((n for n, pat, _ in FAMILIES if re.fullmatch(pat, r["tree"][0])), "Apply another lemma" if not mine.is_tactic(r["tree"]) else "Another tactic")
        if r["tree"] == ("_",):
            f = "Give a step as it is"
        fam[f] += 1
        # nothing is left but steps and hypotheses
        done[f] += all(c[0] in mine.LEAVES or c == ("rfl",) for c in r["tree"][1:])
    return goals, fam, done


def runs(rows, least):
    """Lemmas that follow each other in a `rw`, in at least `least` theorems."""
    decls, files = collections.defaultdict(set), collections.defaultdict(set)
    for r in rows:
        for n in mine.nodes(r["tree"]):
            if re.match(r"(rw|rwa|erw|grw)\b", n[0]):
                for c in n[1:]:
                    xs = []
                    while c[0] == "cons":
                        xs.append(mine.text(c[1], "%e"))
                        c = c[2]
                    for i in range(len(xs)):
                        for j in range(i + 2, len(xs) + 1):
                            if sum(x not in ("_", "← _") for x in xs[i:j]) >= 2:
                                decls[tuple(xs[i:j])].add(r["decl"])
                                files[tuple(xs[i:j])].add(r["module"])
    return sorted(((len(d), len(files[x]), x) for x, d in decls.items() if len(d) >= least), key=lambda y: (-y[0], y[2]))


def listing(a):
    raw, infos = mine.load(a.paths)
    rows = raw if a.exact else mine.simplified(raw)
    found = [p for p in mine.mine(mine.Miner(rows, a.min), a.jobs) if len(p["files"]) >= a.files]
    found.sort(key=lambda p: (-saved(p), -len(p["decls"]), p["text"]))
    kinds = collections.Counter(r["kind"] for r in raw)
    out = [f"{sum(i['theorems'] for i in infos):,} theorems: {kinds['goal']:,} proofs of the goal after steps, {kinds['whole']:,} proofs without steps, "
           f"{kinds['step']:,} proofs of steps. {len(found)} shapes in at least {a.min} theorems, {sum(p['size'] > 1 for p in found)} of them "
           "with two moves or more.", ""]
    goals, fam, done = first_moves(rows)
    out += ["## What the proof of the goal starts with", "", "| | Proofs | Nothing else but named facts | Such as |", "|---|---|---|---|"]
    such = {n: s for n, _, s in FAMILIES}
    for f, n in fam.most_common():
        out.append(f"| {f} | {n} | {done[f]} | {such.get(f, '')} |")
    out += [f"| All | {len(goals)} | {sum(done.values())} | |", ""]
    out += ["## The moves", "", "| | Theorems | Files |", "|---|---|---|"]
    ds, fs = collections.defaultdict(set), collections.defaultdict(set)
    for r in rows:
        for n in mine.nodes(r["tree"]):
            for f, pat, _ in FAMILIES:
                if re.fullmatch(pat, n[0]):
                    ds[f].add((r["module"], r["decl"]))
                    fs[f].add(r["module"])
    out += [f"| {f}, {such[f]} | {len(ds[f])} | {len(fs[f])} |" for f in sorted(ds, key=lambda f: -len(ds[f]))] + [""]
    more = [p for p in found if p["size"] > 1]
    for title, ps in (("Shapes made of tactics, logic and order", [p for p in more if general(p)]),
                      ("Shapes with a lemma about something", [p for p in more if not general(p)])):
        short = distinct(ps)
        out += [f"## {title}", "", f"{len(ps)} shapes, {len(short)} without variants.", ""] + table(short, rows, a.top) + [""]
    out += ["## Lemmas that follow each other in a `rw`", "", "| Theorems | Files | Lemmas |", "|---|---|---|"]
    out += [f"| {n} | {f} | `{', '.join(x)}` |" for n, f, x in runs(raw, a.min)] + [""]
    text = "\n".join(out)
    if a.out:
        pathlib.Path(a.out).write_text(text)
    else:
        print(text)
    if a.full:
        one = sorted((p for p in found if p["size"] == 1), key=lambda p: (-len(p["decls"]), p["text"]))
        pathlib.Path(a.full).write_text("\n".join(
            ["# Every shape that recurs", "", "Written by `scripts/patterns/run.py list --full`. [patterns.md](patterns.md) says what this is.", "",
             f"## Two moves or more ({len(more)})", ""] + table(more, rows, None) + ["", f"## One move ({len(one)})", ""] + table(one, rows, None)) + "\n")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("read")
    r.add_argument("--out", required=True)
    r.add_argument("--exclude", action="append", default=[])
    r.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    r.add_argument("paths", nargs="+")
    li = sub.add_parser("list")
    li.add_argument("--min", type=int, default=3)
    li.add_argument("--top", type=int, default=30)
    li.add_argument("--files", type=int, default=1)
    li.add_argument("--exact", action="store_true")
    li.add_argument("--full")
    li.add_argument("--out")
    li.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    li.add_argument("paths", nargs="+")
    a, rest = ap.parse_known_args()
    opts = [o for o in rest if o.startswith("-D")]
    if len(opts) != len(rest):
        ap.error(f"unknown arguments: {rest}")
    read(a, opts or ["-DautoImplicit=false"]) if a.cmd == "read" else listing(a)


if __name__ == "__main__":
    main()
