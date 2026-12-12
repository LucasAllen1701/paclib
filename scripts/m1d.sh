#!/usr/bin/env bash
# M1d: corpus study (see docs/M1d.md). Reruns M1c (tactic-level compression with the compile
# check, and its optimistic bound) and the M4a Stage A census, unchanged, on less curated corpora.
# Needs the Mathlib build cache (`lake exe cache get`; Mathlib is never built from source). Each
# lean job peaks at about 1 GB; JOBS=3 fits the 8 GB laptop. Takes several hours in all.
set -euo pipefail
cd "$(dirname "$0")/.."
export JOBS=${JOBS:-3}
lake build paclib
# 0. fetch the third-party corpora at their pinned commits into .lake/corpora/ (not committed)
scripts/m1d/fetch.sh

# 1. Tao, Analysis I companion: the `Analysis` library (the import closure of Analysis.lean).
#    Its modules import each other, so all of them are compiled first, JOBS at a time.
python3 scripts/m1d/build.py --jobs "$JOBS" @scripts/m1d/analysis.txt
scripts/m1d/corpus.sh analysis Analysis

# 2. Mathlib's Archive/ and Counterexamples/ at the pinned Mathlib commit; only the few Archive
#    modules that other files import need building (with Lake: they use the module system)
lake build Archive.Examples.IfNormalization.Statement Archive.Kuratowski Archive.MiuLanguage.Basic \
  Archive.MiuLanguage.DecisionNec
scripts/m1d/corpus.sh archive Archive

# 3. compfiles at the last commit pinning Lean v4.36.0 and the same Mathlib; only its
#    ProblemExtraction commands and the one problem file another file imports need building
lake build ProblemExtraction Compfiles.Usa1981P5
scripts/m1d/corpus.sh compfiles Compfiles

# 4. the Euclid–Euler original proof (a tiny corpus in Lucas's own style; not counted for the bar)
scripts/m1d/corpus.sh euclid-euler EuclidEuler

# 5. tables for docs/M1d.md
python3 scripts/m1d/report.py analysis:"Analysis I" archive:"Archive + Counterexamples" \
  compfiles:compfiles euclid-euler:"Euclid–Euler (original)" > data/m1d/report.md
