#!/usr/bin/env python3
"""E1: the H-formalizer metaprogram (Paclib/HForm.lean) on one working copy.

Runs `paclib hform` on the theorems listed in data/e1/hform/MODULE.only (default: every theorem),
replaces each checked new proof in the working copy, and keeps the ones with which the file still
compiles (batch.apply_batch). Log: data/e1/hform/MODULE.json.

Usage: python3 scripts/e1/hform.py MODULE [--all]
"""
import argparse, json, os, subprocess, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, HERE)
import work  # noqa: E402
import hoist  # noqa: E402
import batch  # noqa: E402

ROOT = hoist.ROOT
OUT = "data/e1/hform"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mod")
    ap.add_argument("--all", action="store_true")
    a = ap.parse_args()
    os.makedirs(OUT, exist_ok=True)
    out = f"/tmp/e1-hform-{a.mod}.json"
    only = [] if a.all else ["--only", f"{OUT}/{a.mod}.only"]
    env = dict(os.environ, PACLIB_SOURCE_ROOT=ROOT)
    r = subprocess.run(["lake", "env", ".lake/build/bin/paclib", "hform", "--out", out] + only
                       + work.lean_args(a.mod) + [a.mod], env=env, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"hform failed:\n{r.stdout[-2000:]}{r.stderr[-3000:]}")
    j = json.load(open(out))
    wp = os.path.join(ROOT, work.rel(a.mod))
    edits = []
    for t in j["theorems"]:
        if not t.get("ok"):
            continue
        pad = " " * t["col"]
        text = "by\n" + "\n".join(pad + l for l in t["lines"])
        edits.append({"start": t["start"], "end": t["end"], "text": text.encode(), "theorem": t["theorem"],
                      "rec": {"theorem": t["theorem"]}})
    kept = batch.apply_batch(a.mod, wp, edits)
    keptN = {e["theorem"] for e in kept}
    log = []
    for t in j["theorems"]:
        rec = {k: t.get(k) for k in ("theorem", "ok", "why", "steps", "inline", "merges", "wraps")}
        rec["result"] = "kept" if t["theorem"] in keptN else ("dropped by the file check" if t.get("ok") else "not built")
        e = next((e for e in edits if e["theorem"] == t["theorem"]), None)
        if e and "error" in e:
            rec["error"] = e["error"]
        rec["lines"] = t.get("lines")
        log.append(rec)
    json.dump({"module": a.mod, "seconds": j["seconds"], "theorems": log}, open(f"{OUT}/{a.mod}.json", "w"),
              indent=1, ensure_ascii=False)
    built = sum(1 for t in j["theorems"] if t.get("ok"))
    print(f"{a.mod}: {len(j['theorems'])} theorems, {built} new proofs checked in Lean, {len(kept)} kept")


if __name__ == "__main__":
    main()
