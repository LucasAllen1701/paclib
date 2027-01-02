#!/usr/bin/env python3
"""Read the proofs of many built modules for parts that repeat (docs/repeats.md).

usage: repeats.py run OUT.jsonl [--jobs N] [--seconds N] MODULE…   or @FILE with one module on each line
       repeats.py show FILE.jsonl… [--kind facts|calls|constructions|halves] [--sample N]
       repeats.py files N ROUND       N modules of Mathlib with at least 20 lines that begin with `have` or `let`, drawn with a fixed seed; those of
                                      earlier rounds are left out
       repeats.py proofs N ROUND      N theorems with at least 8 `have`s and `let`s from the modules that `files 120 ROUND` draws, to be read by hand
"""
import collections, glob, json, os, random, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.join(HERE, "..", "..")
MATHLIB = os.path.join(BASE, ".lake", "packages", "mathlib")
SEED = 20261230


def run(out, mods, jobs, seconds):
    exe = os.path.join(BASE, ".lake", "build", "bin", "paclib")
    with tempfile.TemporaryDirectory() as tmp:
        ps = []
        for i in range(min(jobs, len(mods))):
            part = os.path.join(tmp, f"{i}.jsonl")
            ps.append((part, subprocess.Popen([exe, "repeats", "--out", part, "--seconds", str(seconds)] + mods[i::jobs], cwd=BASE)))
        bad = [part for part, p in ps if p.wait() != 0]
        with open(out, "w") as f:
            for part, _ in ps:
                if os.path.exists(part):
                    f.write(open(part).read())
    rs = [json.loads(x) for x in open(out)]
    ms = [r for r in rs if "read" in r]
    ts = [r for r in rs if "theorem" in r]
    n = collections.Counter()
    for r in ts:
        if r.get("failed"):
            n["failed"] += 1
            continue
        for k in ("facts", "calls", "constructions"):
            n[k] += len(r[k])
        n["halves"] += r["swap"] and len(r["pairs"]) > 0
    print(f"{len(ms)} of {len(mods)} modules, {sum(r['read'] for r in ms)} proofs read, {sum(r['notRead'] for r in ms)} left for time; "
          f"{len(ts)} with a repeat: {dict(n)}")
    if bad:
        sys.exit(f"{len(bad)} runs stopped with an error")


def lines(r, kind):
    indent = lambda s: s.replace("\n", "\n    ")
    if r.get("failed"):
        return
    if kind in (None, "facts"):
        for x in r["facts"]:
            yield f"lemma for {', '.join(x['steps'])}, saves {x['saves']}" + (f", nothing needs {', '.join(x['gone'])}" if x["gone"] else "") + f"\n    {indent(x['lemma'])}"
    if kind in (None, "calls"):
        for x in r["calls"]:
            yield f"a lemma would save little: {', '.join(x)}"
    if kind in (None, "constructions"):
        for x in r["constructions"]:
            yield f"construction for {', '.join(x['lets'])}; near {', '.join(x['near'])}\n    {indent(x['value'])}"
    if kind in (None, "halves") and r["pairs"]:
        yield f"{'halves' if r['swap'] else 'renaming'} {', '.join(r['turn'])}: {', '.join(r['pairs'])}; alone: {'; '.join(r['alone'])}"


def show(files, kind, sample):
    rs = [(r, x) for f in files for l in open(f) for r in [json.loads(l)] if "theorem" in r for x in lines(r, kind)]
    if sample:
        random.Random(SEED).shuffle(rs)
        rs = rs[:sample]
    for i, (r, x) in enumerate(rs, 1):
        print(f"{i}. {r['theorem']} ({r['module']}, {r['steps']} steps)\n  {x}\n")


def files(n, which=1):
    before = set(m for r in range(1, which) for m in files(120, r))
    out = []
    for p in sorted(glob.glob(os.path.join(MATHLIB, "Mathlib", "**", "*.lean"), recursive=True)):
        m = os.path.relpath(p, MATHLIB)[:-5].replace("/", ".")
        if m.split(".")[1] in ("Tactic", "Lean", "Util", "Testing", "Deprecated", "Std") or m in development() | before:
            continue
        if len(re.findall(r"^\s+(?:· |<;> )?(?:have|let) ", open(p, encoding="utf-8").read(), re.M)) >= 20:
            out.append(m)
    return sorted(random.Random(SEED + which - 1).sample(out, n))


def proofs(n, which=1):
    out = []
    for m in files(120, which):
        ls = open(os.path.join(MATHLIB, *m.split(".")) + ".lean", encoding="utf-8").read().split("\n")
        starts = [i for i, l in enumerate(ls) if re.match(r"(?:@\[.*\] *)?(?:protected |private |nonrec |noncomputable )*(?:theorem|lemma) ", l)]
        for i in starts:
            j = next((j for j in range(i + 1, len(ls)) if re.match(r"\S", ls[j]) and not re.match(r"[·)⟩]", ls[j])), len(ls))
            if sum(bool(re.match(r"\s+(?:· |<;> )*(?:have|let) ", l)) for l in ls[i:j]) >= 8:
                out.append(f"{m}:{i + 1}-{j}")
    return sorted(random.Random(SEED + which - 1).sample(out, n))


def development():
    return set(open(os.path.join(HERE, "repeats_development.txt")).read().split())


def option(args, name, default):
    if name in args:
        i = args.index(name)
        v = args[i + 1]
        del args[i:i + 2]
        return v
    return default


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[:1] == ["files"]:
        print("\n".join(files(int(a[1]), int(a[2]) if len(a) > 2 else 1)))
    elif a[:1] == ["proofs"]:
        print("\n".join(proofs(int(a[1]), int(a[2]) if len(a) > 2 else 1)))
    elif a[:1] == ["show"]:
        kind, sample = option(a, "--kind", None), int(option(a, "--sample", 0))
        show(a[1:], kind, sample)
    elif a[:1] == ["run"] and len(a) > 2:
        jobs, seconds = int(option(a, "--jobs", os.cpu_count() or 1)), int(option(a, "--seconds", 60))
        run(a[1], [m for x in a[2:] for m in (open(x[1:]).read().split() if x[0] == "@" else [x])], jobs, seconds)
    else:
        sys.exit(__doc__)
