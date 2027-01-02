#!/usr/bin/env python3
"""State Mathlib's theorems about several rings for a system of rings, and count how many work (docs/ring-systems.md).

  python3 scripts/gen/systems.py OUT [--jobs N] [--parts N] [--pairs]    about a minute with five jobs, each with up to 4 GB

Without `--pairs` it reads the theorems with a hypothesis `RingHomCompTriple`, and with it also those that only have a `RingHomInvPair`, which are twice as many.
Writes OUT/K.jsonl with a line for each theorem and OUT/theorems.lean with the text of those that Lean accepts, and prints the counts.
"""
import argparse, collections, concurrent.futures as cf, json, os, pathlib, subprocess, sys

p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
p.add_argument("out", type=pathlib.Path)
p.add_argument("--jobs", type=int, default=2)
p.add_argument("--parts", type=int)
p.add_argument("--pairs", action="store_true")
a = p.parse_args()
parts = a.parts or a.jobs
a.out.mkdir(parents=True, exist_ok=True)


def run(k):
    env = {**os.environ, "PART": f"{k}/{parts}", "PAIRS": "1" if a.pairs else ""}
    r = subprocess.run(["lake", "env", "lean", "scripts/gen/Systems.lean"], capture_output=True, text=True, env=env)
    (a.out / f"{k}.jsonl").write_text(r.stdout)
    return r.returncode


with cf.ThreadPoolExecutor(a.jobs) as ex:
    codes = list(ex.map(run, range(parts)))
if any(codes):
    sys.exit("Lean failed on a part. See the last line of its file in " + str(a.out))
rows = sorted((json.loads(l) for k in range(parts) for l in open(a.out / f"{k}.jsonl")), key=lambda r: r["theorem"])
general = [r for r in rows if "error" not in r]
text = [r for r in general if "text" in r]
print(f"{len(rows)} theorems. {len(general)} have a general form, and {sum(r['back'] for r in general)} of those give the original back. "
      f"{len(text)} come out as text that Lean accepts, {sum(r['own'] for r in text)} of them with the proof of the original.")
for (n, reason) in collections.Counter(r["error"].split("\n")[0] for r in rows if "error" in r).items():
    print(f"  {reason}: {n}")
(a.out / "theorems.lean").write_text("import Mathlib\nimport Paclib.Algebra.Ring.CompTypeclasses\n\n" + "\n\n".join(
    f"/-- `{r['theorem']}` -/\n{r['text']}" if not r["text"].startswith("open") else f"-- `{r['theorem']}`\n{r['text']}" for r in text) + "\n")
