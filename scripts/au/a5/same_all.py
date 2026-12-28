#!/usr/bin/env python3
"""A5, step 1: `paclib same --all` on every file of an outside project, in that project's own build.

The project must be built first (`lake build` in its folder), and the paclib tools built at the
project's Lean version (see docs/A5.md: a copy of `Paclib/Tactic` and `Main.lean` with the project's
`lean-toolchain`). Each module is elaborated in its own process, as in A4. A module that fails or
runs out of time is recorded and skipped.

usage: same_all.py --project DIR --exe PACLIB_EXE --out OUTDIR [--jobs 3] [--timeout 1800]
                   [--source-root DIR] [--opt -Dname=value]... (--modules FILE | --globs DIR...)

--source-root: a folder with each module's source at its module path, for projects whose libraries
have their own srcDir (the ETH project; a folder of links does).

--globs DIR: every .lean file under DIR (relative to the project), as a module name.
Writes OUTDIR/MODULE.json for each module and OUTDIR/_status.json.
"""
import argparse, json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor


def modules_under(project, d):
    out = []
    for root, _, files in os.walk(os.path.join(project, d)):
        for f in files:
            if f.endswith(".lean"):
                rel = os.path.relpath(os.path.join(root, f), project)[:-5]
                out.append(rel.replace(os.sep, "."))
    return sorted(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--project", required=True)
    ap.add_argument("--exe", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--timeout", type=int, default=1800)
    ap.add_argument("--source-root", help="where the sources are, as MODULE paths (default: the project)")
    ap.add_argument("--modules")
    ap.add_argument("--globs", nargs="*", default=[])
    ap.add_argument("--opt", action="append", default=["-DautoImplicit=false"])
    a = ap.parse_args()
    project = os.path.abspath(a.project)
    exe = os.path.abspath(a.exe)
    out = os.path.abspath(a.out)
    os.makedirs(out, exist_ok=True)
    mods = []
    if a.modules:
        mods += [l.strip() for l in open(a.modules) if l.strip() and not l.startswith("#")]
    for g in a.globs:
        mods += modules_under(project, g)
    # the environment that `lake env` sets, read once: a `lake` next to each file takes a second and 1 GB
    r = subprocess.run(["lake", "env", "env", "-0"], cwd=project, capture_output=True, text=True, check=True)
    env = dict(kv.split("=", 1) for kv in r.stdout.split("\0") if "=" in kv)
    env["PACLIB_SOURCE_ROOT"] = os.path.abspath(a.source_root or project)
    status_path = os.path.join(out, "_status.json")
    status = json.load(open(status_path)) if os.path.exists(status_path) else {}

    def one(m):
        dst = os.path.join(out, m + ".json")
        if os.path.exists(dst) or status.get(m, {}).get("ok") is False:
            return m, status.get(m, {"ok": True, "secs": None, "cached": True})
        t = time.time()
        try:
            r = subprocess.run([exe, "same", "--all", "--out", dst] + a.opt + [m],
                               cwd=project, env=env, capture_output=True, text=True,
                               timeout=a.timeout)
            ok = r.returncode == 0 and os.path.exists(dst)
            err = "" if ok else (r.stdout[-800:] + r.stderr[-800:])
        except subprocess.TimeoutExpired:
            ok, err = False, "timeout"
        return m, {"ok": ok, "secs": round(time.time() - t, 1), "err": err}

    done = 0
    with ThreadPoolExecutor(a.jobs) as ex:
        for m, s in ex.map(one, mods):
            status[m] = s
            done += 1
            if done % 20 == 0 or not s["ok"]:
                json.dump(status, open(status_path, "w"), indent=1)
                print(f"[{done}/{len(mods)}] {m} {s}", flush=True)
    json.dump(status, open(status_path, "w"), indent=1)
    bad = [m for m, s in status.items() if not s["ok"]]
    print(f"done: {len(mods)} modules, {len(bad)} failed")


if __name__ == "__main__":
    main()
