#!/usr/bin/env python3
"""M1d: compile corpus modules (and the corpus modules they import) to .olean files, at most JOBS
`lean` processes at a time, in import order.

Lake has no job limit, and a Lean job needs about 1 GB, so on the 8 GB laptop a plain `lake build`
of a corpus library can run out of memory. This script compiles each module with
`lake env lean -o`, writing into paclib's own build directory (`.lake/build/lib/lean`), which
`lake env` already puts on LEAN_PATH. Mathlib comes from its build cache (`lake exe cache get`);
only modules whose source is under `.lake/corpora/` and that do not use the module system are
compiled (Mathlib's Archive and compfiles' ProblemExtraction do; build those few with
`lake build MODULE`). A module whose .olean is newer than its source and its imports is skipped.

usage: build.py [--jobs N] [--deps-only] MODULE...   (or @FILE: a corpus list, one module per line)

With --deps-only, only the corpus modules that the given modules import are compiled (enough to
extract and compile the given modules themselves).
"""
import argparse, os, re, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "m1c"))
import imports as impgraph  # noqa: E402

OUT = ".lake/build/lib/lean"
OWN = ".lake/corpora/"
MODULE_HEADER = re.compile(r"^module\s*$", re.M)


def own(mod):
    p = impgraph.source(mod)
    return (p is not None and p.startswith(OWN)
            and not MODULE_HEADER.search(open(p, encoding="utf-8").read().split("\n/-!", 1)[0]))


def olean(mod):
    return os.path.join(OUT, mod.replace(".", "/") + ".olean")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=int(os.environ.get("JOBS", "3")))
    ap.add_argument("--deps-only", action="store_true")
    ap.add_argument("mods", nargs="+")
    a = ap.parse_args()
    roots = []
    for m in a.mods:
        roots += open(m[1:]).read().split() if m.startswith("@") else [m]
    stack = [d for r in roots for d in impgraph.imports(r)] if a.deps_only else list(roots)
    todo = set()
    while stack:
        m = stack.pop()
        if m in todo or not own(m):
            continue
        todo.add(m)
        stack += impgraph.imports(m)
    deps = {m: [d for d in impgraph.imports(m) if d in todo] for m in todo}
    done, failed = {}, set()
    lock = threading.Condition()

    def stale(m):
        o = olean(m)
        if not os.path.exists(o):
            return True
        t = os.path.getmtime(o)
        return os.path.getmtime(impgraph.source(m)) > t or any(
            os.path.getmtime(olean(d)) > t for d in deps[m])

    def build(m):
        with lock:
            lock.wait_for(lambda: all(d in done for d in deps[m]))
            bad = [d for d in deps[m] if not done[d]]
        if bad:
            ok, msg = False, f"skipped: imports failed {bad[:3]}"
        elif not stale(m):
            ok, msg = True, "up to date"
        else:
            o = olean(m)
            os.makedirs(os.path.dirname(o), exist_ok=True)
            t0 = time.time()
            r = subprocess.run(["lake", "env", "lean", "-o", o, "-i", o[:-6] + ".ilean",
                                impgraph.source(m)], capture_output=True, text=True)
            errs = [l for l in (r.stdout + r.stderr).splitlines() if ": error" in l]
            ok = r.returncode == 0 and not errs
            msg = f"{time.time() - t0:.0f} s" if ok else "FAILED\n" + (r.stdout + r.stderr)[:3000]
            if not ok and os.path.exists(o):
                os.remove(o)
        print(f"{m}: {msg}", flush=True)
        with lock:
            done[m] = ok
            lock.notify_all()

    # topological order, so that a worker never waits on a module no other worker has started
    order, seen = [], set()

    def visit(m):
        if m in seen:
            return
        seen.add(m)
        for d in deps[m]:
            visit(d)
        order.append(m)
    for m in sorted(todo):
        visit(m)
    with ThreadPoolExecutor(a.jobs) as ex:
        list(ex.map(build, order))
    bad = sorted(m for m, ok in done.items() if not ok)
    print(f"{len(done) - len(bad)}/{len(done)} modules built" + (f"; failed: {bad}" if bad else ""))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
