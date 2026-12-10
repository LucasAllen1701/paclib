#!/usr/bin/env bash
# Run the M1a normal-form measurement (SPEC §5.3, §8) on the toy corpus and the Mathlib slice,
# in both flattening modes. Needs the Mathlib build cache: run `lake exe cache get` once first.
# Results: data/{toy,slice}{,-full}/summary.json and DIR/MODULE.nf.lean (see docs/M1a.md).
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
TOY=(ToyCorpus.Logic ToyCorpus.Nat ToyCorpus.List ToyCorpus.Shared)
SLICE=(Mathlib.Order.Lattice Mathlib.Logic.Relation Mathlib.Algebra.Group.Basic)
lake exe paclib extract --out data/toy --min-rate 95 --min-nf-rate 95 "${TOY[@]}"
lake exe paclib extract --out data/toy-full --flatten full --min-nf-rate 95 "${TOY[@]}"
lake exe paclib extract --out data/slice --min-rate 90 --min-nf-rate 90 "${SLICE[@]}"
lake exe paclib extract --out data/slice-full --flatten full --min-nf-rate 90 "${SLICE[@]}"
