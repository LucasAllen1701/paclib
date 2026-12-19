#!/usr/bin/env bash
# E1 piece 4, second pass on one module's working copy (after run_file.sh): the extended
# splitter and lemma route (c). Log data/e1/run2/MODULE.log; total patch orig → final in
# scripts/e1/edits/MODULE.e1.patch.
set -u
M=$1
# already run (or running) by another runner
[ -e "data/e1/run2/$M.log" ] && exit 0
mkdir -p data/e1/run2
{
echo "== $M start $(date -u +%FT%TZ)"
timeout ${E1_COLLAPSE_TIMEOUT:-5400} python3 scripts/e1/collapse.py "$M" --again; echo "collapse rc=$?"
timeout ${E1_LEMMAS_TIMEOUT:-5400} python3 scripts/e1/lemmas.py "$M" --again; r=$?; echo "lemmas rc=$r"
[ $r -ne 0 ] && python3 scripts/e1/lemmas.py "$M" --summary
python3 scripts/e1/total_patch.py "$M"
echo "== $M end $(date -u +%FT%TZ)"
} > "data/e1/run2/$M.log" 2>&1
