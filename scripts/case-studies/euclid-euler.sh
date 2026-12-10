#!/usr/bin/env bash
# Euclid–Euler case study (docs/case-studies/euclid-euler/README.md): run M0/M1a, M1b and M1c on
# a hand-written proof (CaseStudies/EuclidEuler/Original.lean) and Mathlib's Archive proof.
# Needs the Mathlib build cache (`lake exe cache get`) and Stitch (`scripts/stitch.sh`).
set -euo pipefail
cd "$(dirname "$0")/../.."
DIR=docs/case-studies/euclid-euler
MODS=(CaseStudies.EuclidEuler.Original Archive.Wiedijk100Theorems.PerfectNumbers)
lake build paclib CaseStudies.EuclidEuler.Original Archive.Wiedijk100Theorems.PerfectNumbers
# M0 + M1a: proof terms and the have/show normal form (data/ee/MODULE.nf.lean)
lake exe paclib extract --out data/ee "${MODS[@]}"
# M1b: library learning over the normal forms (Stitch)
lake exe paclib compress --data data/ee --out data/ee-m1b --learned /tmp/LearnedEE.lean "${MODS[@]}"
# M1c: tactic-level compression, with every rewritten proof compiled
mkdir -p data/ee-m1c
for m in "${MODS[@]}"; do lake exe paclib tactics --out data/ee-m1c "$m"; done
python3 scripts/m1c/compress.py --data data/ee-m1c --corpus "$DIR/corpus.txt" \
  --out data/ee-m1c/compress.json --learned CaseStudies/EuclidEuler/Learned.lean \
  --learned-module CaseStudies.EuclidEuler.Learned --edits "$DIR/edits.json" --work .lake/ee-m1c
# M1c optimistic bound (selection only): 3-character names, constants as parameters, longer windows
python3 scripts/m1c/compress.py --dry --name-len 3 --generic --max-arity 6 --max-len 10 \
  --data data/ee-m1c --corpus "$DIR/corpus.txt" --out data/ee-m1c/bound.json
# the hand-cleaned proof proves the same statements, and the M1c rewrites still compile
lake build CaseStudies
python3 scripts/m1c/check.py "$DIR/edits.json" .lake/ee-check CaseStudies.EuclidEuler.Learned
