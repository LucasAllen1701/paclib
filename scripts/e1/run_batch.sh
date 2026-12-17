#!/usr/bin/env bash
# E1 batches: the reshaping passes on one module's working copy (log data/e1/batch/MODULE.log).
set -u
M=$1
mkdir -p data/e1/batch
{
echo "== $M start $(date -u +%FT%TZ)"
timeout ${E1_CALC_TIMEOUT:-1800} python3 scripts/e1/calc.py "$M"; echo "calc rc=$?"
timeout ${E1_CHAINS_TIMEOUT:-2400} python3 scripts/e1/chains.py "$M"; echo "chains rc=$?"
timeout ${E1_OPENERS_TIMEOUT:-2400} python3 scripts/e1/openers.py "$M"; echo "openers rc=$?"
timeout ${E1_COLLAPSE_TIMEOUT:-5400} python3 scripts/e1/collapse.py "$M" --again; echo "collapse rc=$?"
timeout ${E1_FOLD_TIMEOUT:-2400} python3 scripts/e1/fold.py "$M"; echo "fold rc=$?"
timeout ${E1_LIFT_TIMEOUT:-2400} python3 scripts/e1/lift.py "$M"; echo "lift rc=$?"
timeout ${E1_COLLAPSE_TIMEOUT:-3600} python3 scripts/e1/collapse.py "$M" --again; echo "collapse2 rc=$?"
timeout ${E1_FOLD_TIMEOUT:-2400} python3 scripts/e1/fold.py "$M"; echo "fold2 rc=$?"
timeout ${E1_AU_TIMEOUT:-3600} python3 scripts/e1/au.py "$M"; echo "au rc=$?"
timeout ${E1_SHOW_TIMEOUT:-1200} python3 scripts/e1/show.py "$M"; echo "show rc=$?"
timeout ${E1_LEMMAS_TIMEOUT:-3600} python3 scripts/e1/lemmas.py "$M" --again; r=$?; echo "lemmas rc=$r"
[ $r -ne 0 ] && python3 scripts/e1/lemmas.py "$M" --summary
python3 scripts/e1/total_patch.py "$M"
echo "== $M end $(date -u +%FT%TZ)"
} > "data/e1/batch/$M.log" 2>&1
