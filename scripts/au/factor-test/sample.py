#!/usr/bin/env python3
"""The files of the test in docs/factor.md §4, drawn with a fixed seed.

usage: sample.py outside [2]             24 files of Mathlib's Archive and Counterexamples and of compfiles that no experiment used
       sample.py project DIR SRC N [2]   N built modules of a project, with at least 5 `have`s, that import one another or not
       sample.py lemmas N REPORT...      N of the new lemmas in some report.json, for marking

With `2` at the end, the files of the second run, which are others.
"""
import glob, json, os, random, re, subprocess, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", ".."))
SEED = 20270102
DEVELOPMENT = {"Compfiles.Usa2020P2", "Compfiles.Imo1990P5", "Compfiles.Imo2016P2", "Archive.Imo.Imo2019Q2", "Archive.Imo.Imo2024Q5", "Counterexamples.Phillips"}
SEEN = ("TauCeti.GroupTheory", "TauCeti.Data.Int", "TauCeti.Data.Fin", "TauCeti.Data.Option", "TauCeti.Data.Sym", "TauCeti.Data.Matrix", "TauCeti.Data.Finset",
        "Lib.Group", "Lib.LinearAlgebra.Determinant", "Lib.Derivation")


def draw(files, n, second):
    first = random.Random(SEED).sample(files, min(n, len(files)))
    if not second:
        return sorted(first)
    rest = [x for x in files if x not in first]
    return sorted(random.Random(SEED + 1).sample(rest, min(n, len(rest))))


def outside(second):
    used = set(DEVELOPMENT)
    for f in ("scripts/c1/files.txt", "scripts/au/heldout/files.txt", "scripts/au/a4/files.txt"):
        used |= set(open(os.path.join(ROOT, f)).read().split())
    used |= set(subprocess.run([sys.executable, os.path.join(ROOT, "scripts/gen/join_sample.py"), "outside"], capture_output=True, text=True, check=True).stdout.split())
    out = []
    for root, top in ((".lake/packages/mathlib", "Archive"), (".lake/packages/mathlib", "Counterexamples"), (".lake/corpora/compfiles", "Compfiles")):
        root = os.path.join(ROOT, root)
        for p in sorted(glob.glob(os.path.join(root, top, "**", "*.lean"), recursive=True)):
            m = os.path.relpath(p, root)[:-5].replace(os.sep, ".")
            text = open(p, encoding="utf-8").read()
            if m not in used and len(re.findall(r"\bhave\b", text)) >= 8 and not re.search(r"\bsorry\b", text):
                out.append(m)
    return draw(out, 24, second)


def project(d, src, n, second):
    out = []
    lib = os.path.join(d, ".lake", "build", "lib", "lean")
    for p in sorted(glob.glob(os.path.join(d, src, "**", "*.lean"), recursive=True)):
        rel = os.path.relpath(p, os.path.join(d, "src") if src.startswith("src") else d)[:-5]
        m = rel.replace(os.sep, ".")
        if os.path.exists(os.path.join(lib, rel + ".olean")) and not m.startswith(SEEN) and len(re.findall(r"\bhave\b", open(p, encoding="utf-8").read())) >= 5:
            out.append(m)
    return draw(out, n, second)


if __name__ == "__main__":
    if sys.argv[1] == "outside":
        print("\n".join(outside(sys.argv[2:] == ["2"])))
    elif sys.argv[1] == "project":
        print("\n".join(project(sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5:] == ["2"])))
    else:
        rs = [(os.path.basename(os.path.dirname(f)), r) for f in sorted(sys.argv[3:]) for r in json.load(open(f))["repeats"] if r["result"] == "lemma"]
        random.Random(SEED).shuffle(rs)
        for i, (f, r) in enumerate(rs[:int(sys.argv[2])], 1):
            print(f"### {i}. {f}, {r['way']}, {len(r['calls'])} calls\n\n```lean\n{r['text'].rstrip()}\n```\n")
            print("".join(f"* {c['place']}: `{' '.join(c['text'].split())}`\n" for c in r["calls"]))
