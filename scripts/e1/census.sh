#!/usr/bin/env bash
# E1 Stage A (SPEC §8): run the have-factoring census (Paclib/Tactic/Census.lean) on the C1 sample
# (scripts/c1/files.txt: 24 files plus the Euclid–Euler calibration file) at M1d's pinned commits.
# Writes data/e1/MODULE.json; then scripts/e1/report.py summarizes against the stop rule.
# Needs the Mathlib build cache and the corpus builds (as in scripts/c1/check.sh).
# JOBS (default 3) files run in parallel; each needs about 3 GB.
set -euo pipefail
cd "$(dirname "$0")/../.."
mkdir -p data/e1
lake build paclib
# Left out by the project owner (2026-12-13; see docs/E1.md §3)
EXCLUDE="Analysis.MeasureTheory.Section_1_2_1"
grep -v '^#' scripts/c1/files.txt | awk -v ex="$EXCLUDE" 'NF && $2 != ex { print $1, $2 }' |
  xargs -P "${JOBS:-3}" -L 1 bash -c '
    c=$0; m=$1
    [ -s "data/e1/$m.json" ] && { echo "$m: cached"; exit 0; }
    opts=$(cat "scripts/m1d/$c.opts" 2>/dev/null || true)
    t0=$(date +%s)
    if timeout "${TIMEOUT:-14400}" lake exe paclib census --out "data/e1/$m.json" $opts "$m" > "data/e1/$m.log" 2>&1; then
      echo "$m: ok ($(( $(date +%s) - t0 )) s)"
    else
      echo "$m: FAILED ($(( $(date +%s) - t0 )) s), see data/e1/$m.log"
    fi'
