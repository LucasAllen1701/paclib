#!/usr/bin/env bash
# A3: run the same-statement antiunifier (scripts/au/same.py) on files, one after another.
# usage: run.sh [--heldout] MODULE…   (logs in data/a3/[heldout/]logs/MODULE.log)
cd "$(dirname "$0")/../../.."
export PATH=$HOME/.elan/bin:$PATH
H=""; D=data/a3
if [ "$1" = "--heldout" ]; then H="--heldout"; D=data/a3/heldout; shift; fi
mkdir -p $D/logs
for M in "$@"; do
  echo "== $M $(date +%T)"
  python3 scripts/au/same.py "$M" $H > $D/logs/$M.log 2>&1 || echo "$M FAILED"
  tail -1 $D/logs/$M.log | cut -c1-400
done
echo ALLDONE
