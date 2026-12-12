#!/usr/bin/env python3
"""M1c check (used by CI): apply the committed rewrites (`scripts/m1c/edits.json`) to the pinned
Mathlib sources, add `import Paclib.Learned.Tactics` (or the module given as the third argument),
and compile every rewritten file with
`lean`. Fails if a rewrite no longer matches the source or if any rewritten file has an error.

Extra `lean` arguments (a corpus's lakefile options) can be given in the LEAN_ARGS environment
variable. Needs the Mathlib build cache (`lake exe cache get`) and `lake build LearnedTactics`.
"""
import collections, json, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(__file__))
import imports as impgraph  # noqa: E402
from compress import IMPORT_LINE, LEAN_ARGS  # noqa: E402


def main():
    edits_path = sys.argv[1] if len(sys.argv) > 1 else "scripts/m1c/edits.json"
    work = sys.argv[2] if len(sys.argv) > 2 else ".lake/m1c-check"
    learned = sys.argv[3] if len(sys.argv) > 3 else "Paclib.Learned.Tactics"
    jobs = int(os.environ.get("M1C_JOBS", "2"))
    edits = json.load(open(edits_path, encoding="utf-8"))
    by_mod = collections.defaultdict(list)
    for e in edits:
        by_mod[e["module"]].append(e)
    paths = []
    for mod, es in sorted(by_mod.items()):
        src = open(impgraph.source(mod), "rb").read()
        header_end = 0
        for m in IMPORT_LINE.finditer(src):
            if src[:m.start()].count(b"\n/-!") == 0:
                header_end = max(header_end, src.find(b"\n", m.start()) + 1)
        out = bytearray(src[:header_end] + f"import {learned}\n".encode())
        pos = header_end
        for e in sorted(es, key=lambda e: e["start"]):
            if src[e["start"]:e["stop"]].decode("utf-8") != e["before"]:
                sys.exit(f"{mod}: the source at {e['start']} no longer matches the recorded text")
            out += src[pos:e["start"]] + e["call"].encode()
            pos = e["stop"]
        out += src[pos:]
        p = os.path.join(work, mod.replace(".", "/") + ".lean")
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, "wb").write(out)
        paths.append((mod, p, len(es)))

    def compile_one(x):
        mod, p, n = x
        r = subprocess.run(["lake", "env", "lean", *LEAN_ARGS, p], capture_output=True, text=True)
        return mod, n, r.returncode, r.stdout + r.stderr

    failed = 0
    with ThreadPoolExecutor(jobs) as ex:
        for mod, n, code, out in ex.map(compile_one, paths):
            errs = [l for l in out.splitlines() if ": error" in l]
            status = "ok" if code == 0 and not errs else "FAILED"
            print(f"{status:6} {mod} ({n} rewrites)", flush=True)
            if status != "ok":
                failed += 1
                print(out[:4000])
    print(f"{len(paths) - failed}/{len(paths)} rewritten files compile, {len(edits)} rewrites")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
