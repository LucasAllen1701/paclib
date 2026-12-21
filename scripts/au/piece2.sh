#!/usr/bin/env bash
# A1 piece 2: on each module given (default: E1's batch 1, and Euclid–Euler), put the original file
# in H-form (the H-formalizer, two passes, as in E1 §32), then run the antiunifier and insert its
# lemmas (scripts/au/lemmas.py: two rounds). Logs: data/a1/logs/MODULE.log; results:
# data/a1/lemmas/MODULE.json; patches against the H-form file: scripts/au/edits/MODULE.patch.
# Needs `lake exe cache get`, scripts/m1d/fetch.sh and the corpus builds of scripts/c1/check.sh.
set -uo pipefail
cd "$(dirname "$0")/../.."
export PACLIB_HF_V2=1 PACLIB_HF_MEM_KB=${PACLIB_HF_MEM_KB:-11000000}
MODS=("$@")
[ ${#MODS[@]} -eq 0 ] && MODS=(CaseStudies.EuclidEuler.Original Analysis.Misc.erdos_613
  Analysis.MeasureTheory.Section_1_3_1 Analysis.MeasureTheory.Notation Archive.Imo.Imo2019Q2
  Archive.Imo.Imo2024Q5 Archive.Wiedijk100Theorems.BallotProblem Compfiles.Imo2016P2 Compfiles.Usa2020P2)
mkdir -p data/a1/logs
lake build paclib
for M in "${MODS[@]}"; do
  rel=${M//.//}.lean
  orig=$(python3 -c "import sys; sys.path.insert(0, 'scripts/c1'); import work; print(work.orig_path('$M'))")
  mkdir -p ".lake/e1/src/$(dirname "$rel")"
  # the H-form file is kept in .lake/a1/in (lemmas.py starts from it); FRESH=1 makes it again
  [ "${FRESH:-0}" = 1 ] && rm -f ".lake/a1/in/$rel"
  {
    if [ ! -f ".lake/a1/in/$rel" ]; then
      cp "$orig" ".lake/e1/src/$rel"
      echo "== $M: H-form"
      for pass in 1 2; do python3 scripts/e1/hform.py "$M" --all; done
    fi
    echo "== $M: lemmas"
    python3 scripts/au/lemmas.py "$M"
  } > "data/a1/logs/$M.log" 2>&1
  tail -12 "data/a1/logs/$M.log"
done
