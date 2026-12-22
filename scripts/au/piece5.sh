#!/usr/bin/env bash
# A1 piece 5: the full run. Batch 3, held out until now, goes through the per-file passes of
# pieces 2 and 3 (scripts/au/piece3.sh: the H-formalizer, two passes, then the antiunifier and its
# lemmas, two rounds); batches 1 and 2 keep piece 3's results. Then the cross-file pass (piece 4)
# runs over all 23 files and Euclid–Euler, and scripts/au/bar.py scores the result.
# STAGE=files runs only the per-file passes, STAGE=cross only the cross-file pass.
set -uo pipefail
cd "$(dirname "$0")/../.."
BATCH3=(Analysis.MeasureTheory.Section_1_3_2 Archive.Imo.Imo2024Q3 Counterexamples.GrothendieckPower
  Compfiles.Imo2023P2 Compfiles.Imo2009P6 Compfiles.Usa2014P4 Compfiles.Imo2025P6)
if [ "${STAGE:-all}" != cross ]; then
  scripts/au/piece3.sh "${@:-${BATCH3[@]}}"
fi
if [ "${STAGE:-all}" != files ]; then
  python3 scripts/au/cross.py --all 2>&1 | tee data/a1/logs/cross.log
  python3 scripts/au/bar.py --all --json data/a1/bar-piece5.json
fi
