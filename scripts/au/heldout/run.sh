#!/usr/bin/env bash
# A2 piece 3: the one run of the merge-only antiunifier on held-out files (docs/A1.md §6, §11).
# usage: run.sh MODULE…   (logs in data/a2/heldout/logs/MODULE.log; results by lemmas.py)
cd "$(dirname "$0")/../../.."
export PATH=$HOME/.elan/bin:$PATH PACLIB_A2=1 PACLIB_A2_HELDOUT=1
mkdir -p data/a2/heldout/logs
for M in "$@"; do
  echo "== $M $(date +%T)"
  python3 scripts/au/lemmas.py "$M" > data/a2/heldout/logs/$M.log 2>&1 || echo "$M FAILED"
  tail -3 data/a2/heldout/logs/$M.log
done
echo ALLDONE
