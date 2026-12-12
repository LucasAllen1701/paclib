#!/usr/bin/env python3
"""M4a check (used by CI): re-apply the committed edits (`scripts/m4a/edits.json`: the general
theorems, inserted before their first member, and the members' one-line proofs) to the pinned
Mathlib sources and compile every edited file with `lean`. Fails if an edit no longer matches the
source or if any edited file has an error.

Needs the Mathlib build cache (`lake exe cache get`).
"""
import collections, json, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "m1c"))
import imports as impgraph  # noqa: E402
from compress import LEAN_ARGS  # noqa: E402  (a corpus's lakefile options, M1d)


def main():
    edits_path = sys.argv[1] if len(sys.argv) > 1 else "scripts/m4a/edits.json"
    work = sys.argv[2] if len(sys.argv) > 2 else ".lake/m4a-check"
    jobs = int(os.environ.get("M4A_JOBS", "2"))
    edits = json.load(open(edits_path, encoding="utf-8"))
    by_mod = collections.defaultdict(list)
    for e in edits:
        by_mod[e["module"]].append(e)
    paths = []
    for mod, es in sorted(by_mod.items()):
        src = open(impgraph.source(mod), "rb").read()
        out = bytearray()
        pos = 0
        for e in sorted(es, key=lambda e: (e["start"], e["kind"] != "decl")):
            if e["kind"] == "decl":
                if not src[e["start"]:].decode("utf-8", "replace").startswith(e["anchor"]):
                    sys.exit(f"{mod}: the insertion point at {e['start']} no longer matches")
            elif src[e["start"]:e["stop"]].decode("utf-8") != e["before"]:
                sys.exit(f"{mod}: the source at {e['start']} no longer matches the recorded text")
            out += src[pos:e["start"]] + e["after"].encode()
            pos = e["stop"]
        out += src[pos:]
        p = os.path.join(work, mod.replace(".", "/") + ".lean")
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, "wb").write(out)
        paths.append((mod, p, sum(e["kind"] == "decl" for e in es),
                      sum(e["kind"] == "member" for e in es)))

    def compile_one(x):
        mod, p, nd, nm = x
        r = subprocess.run(["lake", "env", "lean", *LEAN_ARGS, p], capture_output=True, text=True)
        return mod, nd, nm, r.returncode, r.stdout + r.stderr

    failed = 0
    with ThreadPoolExecutor(jobs) as ex:
        for mod, nd, nm, code, out in ex.map(compile_one, paths):
            errs = [l for l in out.splitlines() if ": error" in l]
            status = "ok" if code == 0 and not errs else "FAILED"
            print(f"{status:6} {mod} ({nd} general theorems, {nm} rewritten members)", flush=True)
            if status != "ok":
                failed += 1
                print(out[:4000])
    nd = sum(e["kind"] == "decl" for e in edits)
    nm = sum(e["kind"] == "member" for e in edits)
    print(f"{len(paths) - failed}/{len(paths)} edited files compile: "
          f"{nd} general theorems, {nm} rewritten members")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
