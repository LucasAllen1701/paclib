#!/usr/bin/env python3
"""Run `paclib gen` on modules, several processes at a time, and count the outcomes.

usage: batch.py run --out DIR [--limit N] [--jobs J] (--sample SEED COUNT | MODULE...)
       batch.py report DIR [--show OUTCOME]

`--sample` picks COUNT Mathlib modules at random with a fixed seed. The modules of seed 0 were used
while the tool was written; other seeds are held out.
"""
import argparse, collections, json, pathlib, random, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parents[2]
SKIP = ("Tactic", "Util", "Lean", "Deprecated", "Testing", "Std", "Init")


def sample(seed, count):
    base = ROOT / ".lake/packages/mathlib/Mathlib"
    mods = []
    for f in sorted(base.rglob("*.lean")):
        rel = f.relative_to(base)
        if rel.parts[0] not in SKIP:
            mods.append(".".join(("Mathlib",) + rel.with_suffix("").parts))
    return random.Random(seed).sample(mods, count)


def run(a):
    mods = sample(int(a.sample[0]), int(a.sample[1])) if a.sample else a.modules
    out = pathlib.Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    for f in out.glob("*.jsonl"):  # a run with more jobs leaves files that would be counted again
        f.unlink()

    def one(shard):
        i, ms = shard
        cmd = ["lake", "env", ".lake/build/bin/paclib", "gen", "--root", "Mathlib", "--limit", str(a.limit),
               "--heartbeats", str(a.heartbeats), "--out", str(out / f"{i}.jsonl")] + ms
        p = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
        if p.returncode or p.stderr.strip():
            print(f"shard {i}: exit {p.returncode}\n{p.stderr[-2000:]}", file=sys.stderr)
        return p.returncode

    shards = [(i, mods[i::a.jobs]) for i in range(a.jobs) if mods[i::a.jobs]]
    with ThreadPoolExecutor(a.jobs) as ex:
        codes = list(ex.map(one, shards))
    report(argparse.Namespace(dir=a.out, show=None))
    return max(codes)


def load(d):
    return [json.loads(l) for f in sorted(pathlib.Path(d).glob("*.jsonl")) for l in open(f)]


def report(a):
    rows = load(a.dir)
    thms = {r["theorem"] for r in rows}
    print(f"{len({r['module'] for r in rows})} modules, {len(thms)} theorems, {len(rows)} attempts, "
          f"{sum(r['ms'] for r in rows) / 1000:.0f} process-seconds")
    kinds = ["general", "weak", "trivial", "stuck", "kernel", "timeout"]
    print(f"\n| Target | Attempts | {' | '.join(kinds)} |\n|---|---|{'---|' * len(kinds)}")
    for name, sel in [("a type", True), ("another constant", False)]:
        rs = [r for r in rows if r["isType"] == sel]
        c = collections.Counter(r["outcome"] for r in rs)
        cells = [f"{c[k]} ({100 * c[k] / max(1, len(rs)):.0f}%)" for k in kinds]
        print(f"| {name} | {len(rs)} | {' | '.join(cells)} |")
    good = [r for r in rows if r["outcome"] == "general"]
    print(f"\nTheorems with a general version: {len({r['theorem'] for r in good})} of {len(thms)}")
    h = collections.Counter(min(r["hyps"], 4) for r in good)
    print("General theorems by number of new hypotheses:",
          ", ".join(f"{k if k < 4 else '4+'}: {h[k]}" for k in sorted(h)))
    if a.show:
        for r in rows:
            if r["outcome"] == a.show:
                print(f"\n{r['theorem']}  over  {r['target']}  ({r['hyps']} hypotheses, {r['ms']} ms)\n"
                      f"  {r['text'] or r['reason']}")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--out", required=True)
    r.add_argument("--limit", type=int, default=1000000)
    r.add_argument("--heartbeats", type=int, default=200000)
    r.add_argument("--jobs", type=int, default=4)
    r.add_argument("--sample", nargs=2, metavar=("SEED", "COUNT"))
    r.add_argument("modules", nargs="*")
    q = sub.add_parser("report")
    q.add_argument("dir")
    q.add_argument("--show")
    a = p.parse_args()
    sys.exit(run(a) if a.cmd == "run" else report(a))


if __name__ == "__main__":
    main()
