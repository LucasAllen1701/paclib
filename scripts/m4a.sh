#!/usr/bin/env bash
# M4a: statement-level generalization (statement anti-unification) over the M1c corpus
# (see docs/M4a.md). Needs the Mathlib build cache (`lake exe cache get`; never build Mathlib
# from source). Each lean job peaks at about 1 GB; JOBS=3 fits the 8 GB laptop.
set -euo pipefail
cd "$(dirname "$0")/.."
JOBS=${JOBS:-3}
export M4A_JOBS=$JOBS
lake build paclib
mkdir -p data/m4a
# 1. every written theorem: proof text, tokens, simp/rw lemmas, scope, locals in scope at the
#    proof, and the elaborated statement as paclib IR (~3 min)
xargs -P"$JOBS" -I{} lake env .lake/build/bin/paclib tactics --out data/m4a {} < scripts/m1c/corpus.txt
# 2. Stage A: family census by anti-unification of the statements; applies the stop rule
python3 scripts/m4a/census.py | tee data/m4a/census.log
# 3. Stage B: generalize every family in Lean (`lake exe paclib generalize`, ~30 min)
rm -rf data/m4a/gen
python3 scripts/m4a/generalize.py --jobs "$JOBS"
# 4. place, rewrite, keep rule, compile every edited file, revert, repeat; writes
#    scripts/m4a/edits.json, data/m4a/selected.json and deprecated/Learned/Statements.lean
python3 scripts/m4a/apply.py --jobs "$JOBS"
# 5. the check CI runs: re-apply the edits and compile every edited file
python3 scripts/m4a/check.py
# 6. tables for docs/M4a.md, the alias bound and the Mathlib search for the top 10
python3 scripts/m4a/report.py > data/m4a/report.md
