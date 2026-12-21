#!/usr/bin/env bash
# A1 piece 3: route (c) (sibling theorems and steps, by the first instance's own proof), clusters
# and ranking, on E1's batches 1 and 2 and Euclid–Euler. As piece2.sh: each module's original file
# is put in H-form (the H-formalizer, two passes; kept in .lake/a1/in, FRESH=1 makes it again),
# then the antiunifier runs and its lemmas are inserted (scripts/au/lemmas.py, two rounds).
# HFORM_ONLY=1 only makes the H-form inputs. Logs: data/a1/logs/MODULE.log.
set -uo pipefail
cd "$(dirname "$0")/../.."
export PACLIB_HF_V2=1 PACLIB_HF_MEM_KB=${PACLIB_HF_MEM_KB:-11000000}
MODS=("$@")
[ ${#MODS[@]} -eq 0 ] && MODS=(CaseStudies.EuclidEuler.Original
  Analysis.Misc.erdos_613 Analysis.MeasureTheory.Section_1_3_1 Analysis.MeasureTheory.Notation
  Archive.Imo.Imo2019Q2 Archive.Imo.Imo2024Q5 Archive.Wiedijk100Theorems.BallotProblem
  Compfiles.Imo2016P2 Compfiles.Usa2020P2
  Analysis.Section_11_8 Analysis.MeasureTheory.Section_1_3_5 Analysis.MeasureTheory.Section_1_1_1
  Archive.Imo.Imo2001Q5 Counterexamples.Phillips Counterexamples.AharoniKorman
  Compfiles.Imo1990P5 Compfiles.Usa2018P6)
mkdir -p data/a1/logs
lake build paclib
for M in "${MODS[@]}"; do
  rel=${M//.//}.lean
  orig=$(python3 -c "import sys; sys.path.insert(0, 'scripts/c1'); import work; print(work.orig_path('$M'))")
  mkdir -p ".lake/e1/src/$(dirname "$rel")"
  [ "${FRESH:-0}" = 1 ] && rm -f ".lake/a1/in/$rel"
  {
    if [ ! -f ".lake/a1/in/$rel" ]; then
      cp "$orig" ".lake/e1/src/$rel"
      echo "== $M: H-form"
      for pass in 1 2; do python3 scripts/e1/hform.py "$M" --all; done
      mkdir -p ".lake/a1/in/$(dirname "$rel")"
      cp ".lake/e1/src/$rel" ".lake/a1/in/$rel"
    fi
    if [ "${HFORM_ONLY:-0}" != 1 ]; then
      echo "== $M: lemmas"
      python3 scripts/au/lemmas.py "$M"
    fi
  } >> "data/a1/logs/$M.log" 2>&1
  tail -4 "data/a1/logs/$M.log"
done
