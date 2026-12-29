#!/usr/bin/env python3
"""Find type classes that are stronger than a proof needs, which the generalizer does not do (docs/existing-tools.md, §4).

`try` replaces the classes in the `variable` lines and in the statements of a file by weaker ones, one at a time, and keeps a change if
Lean still compiles the file. It writes the changed copies to a folder and leaves the library alone. A person reads them: a
weaker class can say nothing new (an additive monoid with an action of a ring is a group), and it can change what a
statement means. In `(0 : K) < m / n` for natural numbers `m` and `n`, Lean divides in `ℕ` as soon as `K` has no division.

`check` is for afterwards. It proves each statement that differs from the one at another commit from its new form, which finds the second kind.

`find` works on the proofs and not on the text (`Paclib/Tactic/Gen/Classes.lean`). It looks at each theorem by itself, while `try` can weaken a `variable`
line only when all theorems of the file allow it, and it cannot change what a statement means. It does not see definitions.

Usage, from the root of paclib, with the library built:
  python3 scripts/gen/classes.py find OUT [--jobs N] [--parts N] [--only K ...]   a line for each type variable in OUT/K.jsonl, and a list of what is weaker
  python3 scripts/gen/classes.py try OUT [--jobs N] FILES...      changed copies in OUT, a line for each file in OUT/log.jsonl
  python3 scripts/gen/classes.py check [--base REF] [--jobs N]    exit code 1 if an old statement does not follow

One job takes about 2 GB. The 360 files of 2026-12-29 took about 50 minutes with nine jobs. A run goes on where the last one stopped.
"""
import argparse, concurrent.futures as cf, json, os, pathlib, re, subprocess, sys, tempfile

WEAKER = {
    "Field": ["Semifield", "DivisionRing", "CommRing"], "Semifield": ["DivisionSemiring", "CommSemiring"],
    "DivisionRing": ["DivisionSemiring", "Ring"], "DivisionSemiring": ["Semiring"], "CommRing": ["CommSemiring", "Ring"], "Ring": ["Semiring"],
    "CommSemiring": ["Semiring"], "Semiring": ["NonAssocSemiring", "NonUnitalSemiring"], "NonAssocSemiring": ["NonUnitalNonAssocSemiring"],
    "NonUnitalSemiring": ["NonUnitalNonAssocSemiring"], "AddCommGroup": ["AddCommMonoid", "AddGroup"], "AddGroup": ["AddMonoid"],
    "AddCommMonoid": ["AddMonoid"], "AddMonoid": ["AddZeroClass"], "CommGroup": ["CommMonoid", "Group"], "Group": ["Monoid"],
    "CommMonoid": ["Monoid"], "Monoid": ["MulOneClass"], "LinearOrder": ["PartialOrder", "Lattice"], "PartialOrder": ["Preorder"],
    "Lattice": ["SemilatticeSup", "SemilatticeInf", "PartialOrder"], "SemilatticeSup": ["PartialOrder"], "SemilatticeInf": ["PartialOrder"],
    "CompleteLattice": ["Lattice"], "DistribLattice": ["Lattice"], "BooleanAlgebra": ["DistribLattice"], "Fintype": ["Finite"],
    "NormedAddCommGroup": ["SeminormedAddCommGroup"], "MetricSpace": ["PseudoMetricSpace"], "NontriviallyNormedField": ["NormedField"],
    "NormedCommRing": ["SeminormedCommRing", "NormedRing"], "NormedRing": ["SeminormedRing"],
    "IsStrictOrderedRing": ["", "IsOrderedRing"], "IsOrderedRing": [""], "IsDomain": ["", "NoZeroDivisors"]}  # "" is to leave it out
# For these there is nothing weaker to try. A class that is in neither list is tried only by leaving it out.
SKIP = {"DecidableEq", "DecidablePred", "Decidable", "DecidableRel", "Algebra", "Module", "MulAction", "SMul", "TopologicalSpace",
        "MeasurableSpace", "Preorder", "LE", "LT"}
BINDER = re.compile(r"(?<=\s)\[(?:_?\w+ : )?([A-Z][\w.]*)((?: [^\[\]]*)?)\]")
START = re.compile(r"^(?:@\[[^\n]*\] *)?(?:protected |private |noncomputable |nonrec )*"
                   r"(variable|theorem|lemma|def|structure|class|instance|abbrev|example|inductive)\b", re.M)


def lean(path, *options):
    r = subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", *options, str(path)], capture_output=True, text=True)
    return r.returncode == 0 and "sorry" not in r.stdout, r.stdout


def options(text, m):
    """What to put in the place of the class that `m` found, or nothing if it is not in a statement."""
    starts = list(START.finditer(text, 0, m.start()))
    if not starts or starts[-1].group(1) not in ("variable", "theorem", "lemma"):
        return []
    k = starts[-1]
    head = text[k.start():m.start()]
    if re.search(r":=\s*$|:= by", head, re.M) or "/--" in head or m.group(1) in SKIP:
        return []
    weaker = WEAKER.get(m.group(1), [""])
    division = r"\[(Field|DivisionRing|Semifield|DivisionSemiring)" + re.escape(m.group(2)) + r"\]"
    if m.group(1) == "IsStrictOrderedRing" and re.search(division, text[k.start():m.end() + 200]):
        weaker = [""]  # an ordered ring with division is strictly ordered
    return [f"[{w}{m.group(2)}]" if w else "" for w in weaker]


def weaken(file, out):
    old = text = pathlib.Path(file).read_text()
    name = file.replace("/", "_")
    trial = out / "trial" / name

    def ok(t):
        trial.write_text(t)
        return lean(trial)[0]
    if not ok(text):
        return file, "does not compile", []
    log, tried, again = [], set(), True
    while again:
        again, pos = False, 0
        while m := BINDER.search(text, pos):
            pos = m.end()
            for new in options(text, m):
                before, after = text[:m.start()], text[m.end():]
                if not new:
                    before = before.rstrip(" ")
                    after = after if after[:1] in " \n" else " " + after
                t = before + new + after
                if t not in tried:
                    tried.add(t)
                    if ok(t):
                        log.append((text.count("\n", 0, m.start()) + 1, m.group(0), new))
                        text, again, pos = t, True, m.start()
                        break
    if text != old:
        (out / name).write_text(text)
    trial.unlink()
    return file, "ok", log


def statements(text):
    """(start, end of the statement, end, name) of each theorem."""
    found = []
    for m in re.finditer(r"^(?:@\[[^\]]*\]\s*)?(?:protected )?(?:theorem|lemma) (\S+)", text, re.M):
        depth, i = 0, m.end()
        while i < len(text) and not (depth == 0 and text.startswith(":=", i)):
            depth += (text[i] in "([{⟨⦃") - (text[i] in ")]}⟩⦄")
            i += 1
        rest = re.search(r"\n\n(?=\S)", text[i:])
        found.append((m.start(), i, i + rest.start() if rest else len(text), m.group(1)))
    return found


def explicit(statement):
    """The names of the explicit variables and hypotheses, as far as the statement itself has them."""
    names, depth, i = [], 0, 0
    while i < len(statement):
        c = statement[i]
        if depth == 0 and statement.startswith(" : ", i) or depth == 0 and statement.startswith(" :\n", i):
            break
        if depth == 0 and c == "(" and (m := re.match(r"\(([^():]*?) : ", statement[i:])):
            names += m.group(1).split()
        depth += (c in "([{⟨⦃") - (c in ")]}⟩⦄")
        i += 1
    return " ".join("‹_›" if n == "_" else n for n in names)


def old_statements(file, base, folder):
    """A file with the statements of `file` at `base` that are different now, each proved from the theorem that has its name now."""
    old = subprocess.run(["git", "show", f"{base}:{file}"], capture_output=True, text=True).stdout
    if not old or not os.path.exists(file):
        return None, []
    new = pathlib.Path(file).read_text()
    now = {n: " ".join(new[a:b].split()) for a, b, _, n in statements(new)}
    shared = [[l for l in t.split("\n") if l.startswith("variable")] for t in (old, new)]
    text, pos, names = "", 0, []
    for a, b, end, n in statements(old):
        if a < pos:
            continue
        text += old[pos:a]
        if n in now and (now[n] != " ".join(old[a:b].split()) or shared[0] != shared[1]):
            names.append(n)
            text += re.sub(r"(theorem|lemma) \S+", rf"\1 OldStatement.{n}", old[a:b], count=1)
            args = explicit(old[a:b])
            text += (f":= by\n  first\n  | exact Paclib.{n} {args}\n  | (intros; apply Paclib.{n} <;> first | assumption | infer_instance)"
                     f"\n  | simpa using Paclib.{n} {args}")
        else:
            text += "example : True := trivial"
        pos = end
    text = (text + old[pos:]).replace("\nimport ", f"\nimport {file[:-5].replace('/', '.')}\nimport ", 1)
    path = pathlib.Path(folder) / file.replace("/", "_")
    path.write_text(text)
    return path, names


def find(out, jobs, parts, only):
    """Run scripts/gen/Classes.lean on every theorem of the library, in parts, and list what holds with weaker classes."""
    out.mkdir(parents=True, exist_ok=True)
    root = pathlib.Path("Paclib")
    modules = sorted(str(f)[:-5].replace("/", ".") for f in root.rglob("*.lean") if not str(f).startswith("Paclib/Tactic"))
    text = pathlib.Path("scripts/gen/Classes.lean").read_text()
    file = out / "Classes.lean"
    file.write_text("".join(f"import {m}\n" for m in modules) + text)

    def run(k):
        r = subprocess.run(["lake", "env", "lean", str(file)], capture_output=True, text=True, env={**os.environ, "PART": f"{k}/{parts}"})
        (out / f"{k}.jsonl").write_text(r.stdout)
        return r.returncode
    with cf.ThreadPoolExecutor(jobs) as ex:
        codes = list(ex.map(run, only or range(parts)))
    rows = [json.loads(l) for k in range(parts) if (out / f"{k}.jsonl").exists() for l in open(out / f"{k}.jsonl") if l.startswith("{")]
    good = [r for r in rows if r.get("free") and not r["empty"]]
    print(f"{len(rows)} type variables in {len({r['theorem'] for r in rows})} theorems. {len(good)} can have weaker classes, "
          f"in {len({r['theorem'] for r in good})} theorems. {sum('error' in r for r in rows)} failed.")
    for r in sorted(good, key=lambda r: r["theorem"]):
        print(f"{r['theorem']}: {', '.join(r['before'])} -> {', '.join(r['after']) or 'nothing'}")
    return max(codes, default=0)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    s = p.add_subparsers(dest="cmd", required=True)
    t = s.add_parser("try")
    t.add_argument("out", type=pathlib.Path)
    t.add_argument("files", nargs="+")
    t.add_argument("--jobs", type=int, default=2)
    f = s.add_parser("find")
    f.add_argument("out", type=pathlib.Path)
    f.add_argument("--jobs", type=int, default=2)
    f.add_argument("--parts", type=int, default=6)
    f.add_argument("--only", type=int, nargs="*")
    c = s.add_parser("check")
    c.add_argument("--base", default="origin/main")
    c.add_argument("--jobs", type=int, default=2)
    a = p.parse_args()
    if a.cmd == "find":
        sys.exit(find(a.out, a.jobs, a.parts, a.only))
    if a.cmd == "try":
        (a.out / "trial").mkdir(parents=True, exist_ok=True)
        log = a.out / "log.jsonl"
        done = {json.loads(l)[0] for l in log.read_text().splitlines()} if log.exists() else set()
        with cf.ThreadPoolExecutor(a.jobs) as ex, open(log, "a") as o:
            for r in cf.as_completed([ex.submit(weaken, f, a.out) for f in a.files if f not in done]):
                o.write(json.dumps(r.result(), ensure_ascii=False) + "\n")
                o.flush()
        return
    base = subprocess.run(["git", "merge-base", a.base, "HEAD"], capture_output=True, text=True, check=True).stdout.strip()
    files = subprocess.run(["git", "diff", "--name-only", base, "--", "Paclib"], capture_output=True, text=True, check=True).stdout.split()
    files = [f for f in files if f.endswith(".lean") and not f.startswith("Paclib/Tactic")]
    bad = total = 0
    with tempfile.TemporaryDirectory() as folder, cf.ThreadPoolExecutor(a.jobs) as ex:
        jobs = [(f, *old_statements(f, base, folder)) for f in files]
        jobs = [j for j in jobs if j[2]]
        for (f, path, names), (ok, out) in zip(jobs, ex.map(lambda j: lean(j[1]), jobs)):
            total += len(names)
            if not ok:
                bad += 1
                print(f"{f}: not every old statement follows")
                print("\n".join("  " + l.split("/")[-1] for l in out.split("\n") if "error" in l))
    print(f"{total} statements are different now or have other `variable` lines, in {len(jobs)} files. In {bad} files Lean could not prove all of them.")
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
