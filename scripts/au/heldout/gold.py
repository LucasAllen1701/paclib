#!/usr/bin/env python3
"""A1 held-out set, step 3: the working copy and the check for one file's gold merges.

  gold.py start MODULE   copy the H-form file of step 2 (.lake/heldout/in) to the working copy
                         (.lake/heldout/gold/PATH.lean), unless it is there already
  gold.py check MODULE   compile the working copy and compare every original theorem's elaborated
                         statement with the pinned original's (the step 2 gate); on success write
                         scripts/au/heldout/gold/MODULE.patch (against the H-form file)
"""
import difflib, os, re, shutil, sys

HERE = os.path.dirname(__file__)
sys.path[:0] = [os.path.join(HERE, "..", "..", "c1"), os.path.join(HERE, "..", "..", "e1")]
import work  # noqa: E402

IN, ROOT, OUT = ".lake/heldout/in", ".lake/heldout/gold", "scripts/au/heldout/gold"


def main():
    cmd, mod = sys.argv[1:3]
    rel = work.rel(mod)
    inp, wp = os.path.join(IN, rel), os.path.join(ROOT, rel)
    if cmd == "start":
        if not os.path.exists(wp):
            os.makedirs(os.path.dirname(wp), exist_ok=True)
            shutil.copy(inp, wp)
        print(wp)
        return
    _, e0, O, _ = work.extract(mod, None, "/tmp/gold-orig")
    rc, e1, P, log = work.extract(mod, ROOT, "/tmp/gold-new")
    hyg = lambda t: re.sub(r"\._@\.[^\s:()]*?\._hyg\.\d+", "", t)
    on = {r["name"]: hyg(r["type"]) for r in O}
    pn = {r["name"]: hyg(r["type"]) for r in P}
    changed = sorted(x for x in on if pn.get(x) != on[x])
    if e1 or changed:
        txt = open(log).read() if isinstance(log, str) and os.path.exists(log) else str(log)
        errs = [l for l in txt.splitlines() if "error" in l][:15]
        print("FAILED: errors", e1, "changed", changed[:10])
        print("\n".join(errs))
        sys.exit(1)
    os.makedirs(OUT, exist_ok=True)
    a = open(inp, encoding="utf-8").read().splitlines(keepends=True)
    b = open(wp, encoding="utf-8").read().splitlines(keepends=True)
    open(f"{OUT}/{mod}.patch", "w").writelines(difflib.unified_diff(a, b, "a/" + rel, "b/" + rel))
    print(f"ok: {len(on)} theorems, statements unchanged; patch written")


main()
