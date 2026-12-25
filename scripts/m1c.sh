#!/usr/bin/env bash
# M1c: compression at the tactic level over a widened Mathlib slice (see docs/M1c.md).
# Needs the Mathlib build cache (`lake exe cache get`; never build Mathlib from source).
# Each lean job peaks at about 1 GB (sampled on the 8 GB laptop); JOBS=3 fits there.
set -euo pipefail
cd "$(dirname "$0")/.."
JOBS=${JOBS:-3}
lake build paclib
mkdir -p data/m1c
# 1. tactic scripts, simp? lemma sets and rw constants of every written theorem (~3 min)
xargs -P"$JOBS" -I{} lake exe paclib tactics --out data/m1c {} < scripts/m1c/corpus.txt
# 2. select macros, compile the library, rewrite and compile every corpus file, repeat (~30 min);
#    writes deprecated/Learned/Tactics.lean, scripts/m1c/edits.json and data/m1c/compress.json
python3 scripts/m1c/compress.py --jobs "$JOBS"
# 3. the check CI runs: re-apply the edits and compile every rewritten file
lake build LearnedTactics
python3 scripts/m1c/check.py
# 4. optimistic bounds (selection only, no compile check): 3-character names, constants as
#    parameters, longer windows
python3 scripts/m1c/compress.py --dry --name-len 3 --generic --max-arity 6 --max-len 10 --out data/m1c-bound/compress.json
python3 scripts/m1c/report.py data/m1c/compress.json > data/m1c/report.md
