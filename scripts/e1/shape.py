"""Run `paclib shape` on a module's working copy (Paclib/Tactic/Shape.lean) and return its JSON."""
import json, os, subprocess, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
import work  # noqa: E402

ROOT = ".lake/e1/src"


def shape(mod):
    env = dict(os.environ, PACLIB_SOURCE_ROOT=ROOT)
    out = f"/tmp/e1-shape-{mod}.json"
    r = subprocess.run(["lake", "env", ".lake/build/bin/paclib", "shape", "--out", out] + work.lean_args(mod) + [mod],
                       env=env, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"shape failed:\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    return json.load(open(out))


if __name__ == "__main__":
    d = shape(sys.argv[1])
    print(json.dumps({k: v for k, v in d.items() if k not in ("theorems", "lifts")}))
    import collections
    c = collections.Counter(i.get("kind") for t in d["theorems"] for i in t["items"] if i)
    print("items", dict(c), "lifts", len(d["lifts"]), "finals", sum(1 for t in d["theorems"] if t["final"]))
