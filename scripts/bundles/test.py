#!/usr/bin/env python3
"""Run the bundle search on `BundleExamples.lean` and compare with what it has to find.

Needs `lake build paclib`, and a build of Mathlib for the step that reads the bundles as families. What a family has to look like is
in `FamilyExamples.lean`. This only checks that the search hands over the right hypotheses.
"""
import os, pathlib, subprocess, tempfile

import mine, run

HERE = pathlib.Path(__file__).resolve().parent


def main():
    def sh(*cmd, **env):
        return subprocess.run(cmd, cwd=run.ROOT, check=True, capture_output=True, text=True, env={**os.environ, **env}).stdout

    with tempfile.TemporaryDirectory() as d:
        path = sh("lake", "env", "printenv", "LEAN_PATH").strip() + ":" + d
        sh("lake", "env", "lean", "-o", f"{d}/BundleExamples.olean", str(HERE / "BundleExamples.lean"))
        sh(str(run.ROOT / ".lake/build/bin/paclib"), "bundles", "--steps", "--out", f"{d}/out.jsonl",
           "--root", "BundleExamples", "BundleExamples", LEAN_PATH=path)
        labels, rows, named, _ = run.load_all([f"{d}/out.jsonl"])
        m = mine.Miner(labels, rows, min_support=3)
        bundles = mine.mine(m, 1)
        families = run.lean_families(m, bundles, run.ROOT, 1, [d])
    names = run.Names(labels, named, False)
    got = {}
    laws = {}
    for i, b in enumerate(bundles):
        about, hyps = run.text(m, labels, b)
        same, more = names.find(b["items"])
        key = frozenset(d.split(".")[-1] for d in b["decls"])
        laws[key] = families[i].get("laws")
        got[key] = (b["size"], b["steps"], {n.split(".")[-1] for n in same}, {n.split(".")[-1] for n in more})
        print(", ".join(sorted(key)), "|", *about, "|", ", ".join(hyps), "|", same, more)
    want = {
        frozenset({"one", "two", "three", "four"}): (2, 1, {"Divides"}, {"Proper", "Tagged"}),
        frozenset({"five", "six", "seven"}): (3, 0, set(), set()),
    }
    assert got == want, f"\ngot  {got}\nwant {want}"
    want = {frozenset({"one", "two", "three", "four"}): None, frozenset({"five", "six", "seven"}): ["Function.Injective a"]}
    assert laws == want, f"\ngot  {laws}\nwant {want}"
    print("ok")


if __name__ == "__main__":
    main()
