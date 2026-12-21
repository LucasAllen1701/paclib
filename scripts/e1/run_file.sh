#!/usr/bin/env bash
# E1 piece 4: pieces 1-3 on one module (log data/e1/run/MODULE.log), each with a time cap.
set -u
M=$1
mkdir -p data/e1/run
{
echo "== $M start $(date -u +%FT%TZ)"
timeout ${E1_HOIST_TIMEOUT:-3600} python3 scripts/e1/hoist.py "$M"; echo "hoist rc=$?"
timeout ${E1_COLLAPSE_TIMEOUT:-7200} python3 scripts/e1/collapse.py "$M"; echo "collapse rc=$?"
timeout ${E1_LEMMAS_TIMEOUT:-5400} python3 scripts/e1/lemmas.py "$M"; r=$?; echo "lemmas rc=$r"
[ $r -ne 0 ] && python3 scripts/e1/lemmas.py "$M" --summary
echo "== $M end $(date -u +%FT%TZ)"
} > "data/e1/run/$M.log" 2>&1
exit 0
