#!/usr/bin/env bash
# A1 held-out set, step 2: every held-out file in H-form, with the gate (scripts/au/heldout/hform.py).
# A file already in .lake/heldout/in is only re-checked, so the script can be restarted.
# Logs: data/a1/heldout/logs/MODULE.log.
set -uo pipefail
cd "$(dirname "$0")/../../.."
export PACLIB_HF_V2=1 PACLIB_HF_MEM_KB=${PACLIB_HF_MEM_KB:-11000000}
mkdir -p data/a1/heldout/logs
lake build paclib
grep -v '^#' scripts/au/heldout/files.txt | awk '{print $2}' | while read -r M; do
  python3 scripts/au/heldout/hform.py "$M" >> "data/a1/heldout/logs/$M.log" 2>&1 || echo "$M: FAILED"
  tail -1 "data/a1/heldout/logs/$M.log"
done
