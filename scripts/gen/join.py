#!/usr/bin/env python3
"""Run `paclib join` (docs/join.md) on several modules at once and collect the lines.

usage: join.py OUTDIR [--jobs N] [--seconds N] [--heldout-hform] MODULE... | @LIST

A module that is built is read from its .olean. A module of a corpus of scripts/m1d is elaborated from its source, with the options of its corpus.
A line of LIST is `MODULE` or `CORPUS MODULE …`; lines that start with `#` are left out. With `--heldout-hform`, the
copy in H-form of scripts/au/heldout is read: the original with the patch in scripts/au/heldout/hform.
Writes OUTDIR/MODULE.jsonl and prints what was found.
"""
import argparse, collections, json, os, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
os.chdir(ROOT)
sys.path[:0] = [os.path.join("scripts", "m1c")]
import imports as impgraph  # noqa: E402

BIN = os.environ.get("PACLIB", ".lake/build/bin/paclib")


def corpus(mod):
    p = impgraph.source(mod) or ""
    if p.startswith(".lake/corpora/"):
        return p.split("/")[2]
    return "archive" if mod.split(".")[0] in ("Archive", "Counterexamples") else None


def opts(name):
    p = f"scripts/m1d/{name}.opts"
    return open(p).read().split() if os.path.exists(p) else []


def hform_copy(mod, out):
    dst = os.path.join(out, "in", mod.replace(".", "/") + ".lean")
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    shutil.copy(impgraph.source(mod), dst)
    patch = f"scripts/au/heldout/hform/{mod}.patch"
    if os.path.exists(patch):
        subprocess.run(["patch", "-s", dst, patch], check=True)
    return dst


def run(mod, a, env):
    c = corpus(mod)
    t = time.time()
    cmd = [BIN, "join", "--out", f"{a.out}/{mod}.jsonl", "--seconds", str(a.seconds)]
    cmd += a.ways.split()
    if a.twins:
        cmd += ["--twins", a.twins]
    if a.heldout_hform:
        cmd += ["--file", hform_copy(mod, a.out)]
    elif c:
        cmd += ["--source"]
    else:
        cmd += ["--root", "Mathlib"]
    r = subprocess.run(cmd + (opts(c) if c else []) + [mod], env=env, capture_output=True, text=True, timeout=a.seconds + 900)
    if r.returncode:
        print(f"{mod}: FAILED\n{(r.stdout + r.stderr)[-600:]}", flush=True)
    return mod, time.time() - t


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--seconds", type=int, default=120)
    ap.add_argument("--twins", default="")
    ap.add_argument("--ways", default="", help="more options for `paclib join`, such as \"--standard\" or \"--unfold 3\"")
    ap.add_argument("--heldout-hform", action="store_true")
    ap.add_argument("mods", nargs="+")
    a = ap.parse_args()
    mods = []
    for m in a.mods:
        if m.startswith("@"):
            for line in open(m[1:]):
                w = line.split()
                if w and w[0][0] != "#":
                    mods.append(w[0] if len(w) == 1 else w[1])
        else:
            mods.append(m)
    os.makedirs(a.out, exist_ok=True)
    lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], capture_output=True, text=True, check=True).stdout.strip()
    env = dict(os.environ, LEAN_PATH=lp)
    total = collections.Counter()
    with ThreadPoolExecutor(a.jobs) as ex:
        for mod, secs in ex.map(lambda m: run(m, a, env), mods):
            p = f"{a.out}/{mod}.jsonl"
            c = collections.Counter(json.loads(x)["outcome"] for x in open(p)) if os.path.exists(p) else {}
            total.update(c)
            print(f"{mod}: {secs:.0f} s", dict(c), flush=True)
    print("all:", dict(total))


if __name__ == "__main__":
    main()
