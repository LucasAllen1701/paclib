#!/usr/bin/env bash
# A1 piece 1: put Euclid–Euler and Usa2020P2 in H-form from their original files (the H-formalizer,
# two passes, as in E1 §32), then run the antiunifier on each. Reports: data/a1/MODULE.json.
# Needs `lake exe cache get`, scripts/m1d/fetch.sh and the corpus builds of scripts/c1/check.sh.
set -euo pipefail
cd "$(dirname "$0")/../.."
export PACLIB_HF_V2=1 PACLIB_HF_MEM_KB=${PACLIB_HF_MEM_KB:-11000000}
mkdir -p data/a1 .lake/e1/src/CaseStudies/EuclidEuler .lake/e1/src/Compfiles
cp CaseStudies/EuclidEuler/Original.lean .lake/e1/src/CaseStudies/EuclidEuler/
cp .lake/corpora/compfiles/Compfiles/Usa2020P2.lean .lake/e1/src/Compfiles/
lake build paclib
for M in CaseStudies.EuclidEuler.Original Compfiles.Usa2020P2; do
  for pass in 1 2; do python3 scripts/e1/hform.py "$M" --all; done
  python3 scripts/e1/score.py .lake/e1/src "$M" "/tmp/a1-score-$M.json"
  opts=""; [ "$M" = Compfiles.Usa2020P2 ] && opts=$(cat scripts/m1d/compfiles.opts)
  PACLIB_SOURCE_ROOT=.lake/e1/src lake env .lake/build/bin/paclib au --max 30000 --pairs 1000 \
    --out "data/a1/$M.json" $opts "$M"
  python3 scripts/au/show.py "data/a1/$M.json"
done
