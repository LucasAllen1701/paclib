"""E1 batches: hoist nested steps on the current working copy (the owner's rule of 2026-12-18:
hoisting runs again after each pass, so nested steps that later passes create are hoisted too).
Unlike hoist.py, the working copy is not reset from the original file.

Usage: python3 scripts/e1/hoist_pass.py MODULE TAG [--passes N]
Appends the moves to data/e1/hoist_again/MODULE.json under TAG.
"""
import argparse, json, os, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, HERE)
import work  # noqa: E402
import hoist  # noqa: E402

OUT = "data/e1/hoist_again"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mod")
    ap.add_argument("tag")
    ap.add_argument("--passes", type=int, default=10)
    a = ap.parse_args()
    wp = os.path.join(hoist.ROOT, work.rel(a.mod))
    log = hoist.run_passes(a.mod, wp, a.passes)
    os.makedirs(OUT, exist_ok=True)
    path = f"{OUT}/{a.mod}.json"
    d = json.load(open(path)) if os.path.exists(path) else {}
    d[a.tag] = log
    json.dump(d, open(path, "w"), indent=1, ensure_ascii=False)
    moved = sum(1 for r in log if str(r.get("result", "")).startswith(("moved", "calc")))
    print(f"{a.mod} [{a.tag}]: hoisted {moved}")


if __name__ == "__main__":
    main()
