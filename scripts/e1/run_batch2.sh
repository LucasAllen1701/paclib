#!/usr/bin/env bash
# E1 batches, run 4: the recursive procedure (SPEC §8, the owner's decisions of 2026-12-18).
# Every pass works at every depth; hoisting runs again after each reshaping pass, and the
# reshaping passes run twice so that steps created by one pass are reshaped by the others.
# Log: data/e1/batch/MODULE.log
set -u
M=$1
mkdir -p data/e1/batch
T=${E1_PASS_TIMEOUT:-2400}
run() { local name=$1; local t=$2; shift 2; timeout ${t} "$@"; echo "$name rc=$?"; }
{
echo "== $M start $(date -u +%FT%TZ)"
for r in 1 2; do
  run prep$r ${T} python3 scripts/e1/prep.py "$M"
  run calc$r ${T} python3 scripts/e1/calc.py "$M"
  run hoist_calc$r ${T} python3 scripts/e1/hoist_pass.py "$M" calc$r
  run chains$r ${T} python3 scripts/e1/chains.py "$M"
  run hoist_chains$r ${T} python3 scripts/e1/hoist_pass.py "$M" chains$r
  run openers$r ${T} python3 scripts/e1/openers.py "$M"
  run collapse$r ${E1_COLLAPSE_TIMEOUT:-5400} python3 scripts/e1/collapse.py "$M" --again
  run fold$r ${T} python3 scripts/e1/fold.py "$M"
  run hoist_fold$r ${T} python3 scripts/e1/hoist_pass.py "$M" fold$r
done
run lift ${T} python3 scripts/e1/lift.py "$M"
run hoist_lift ${T} python3 scripts/e1/hoist_pass.py "$M" lift
run collapse3 ${E1_COLLAPSE_TIMEOUT:-3600} python3 scripts/e1/collapse.py "$M" --again
run fold3 ${T} python3 scripts/e1/fold.py "$M"
run au ${E1_AU_TIMEOUT:-3600} python3 scripts/e1/au.py "$M"
run show ${T} python3 scripts/e1/show.py "$M"
timeout ${E1_LEMMAS_TIMEOUT:-3600} python3 scripts/e1/lemmas.py "$M" --again; r=$?; echo "lemmas rc=$r"
[ $r -ne 0 ] && python3 scripts/e1/lemmas.py "$M" --summary
python3 scripts/e1/total_patch.py "$M"
echo "== $M end $(date -u +%FT%TZ)"
} > "data/e1/batch/$M.log" 2>&1
