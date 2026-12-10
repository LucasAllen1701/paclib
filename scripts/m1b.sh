#!/usr/bin/env bash
# Run the M1b compression measurement (SPEC §5.4, §8) on the toy corpus and the Mathlib slice.
# Needs the Mathlib build cache (`lake exe cache get`) and a Rust toolchain for Stitch.
# Results: data/{toy,slice}-m1b/compress.json, DIR/MODULE.m1b.lean, and the learned libraries
# Paclib/Learned/{Toy,Slice}.lean (see docs/M1b.md).
set -euo pipefail
cd "$(dirname "$0")/.."
[ -x .lake/stitch/target/release/compress ] || scripts/stitch.sh
lake build
TOY=(ToyCorpus.Logic ToyCorpus.Nat ToyCorpus.List ToyCorpus.Shared)
SLICE=(Mathlib.Order.Lattice Mathlib.Logic.Relation Mathlib.Algebra.Group.Basic)
lake exe paclib extract --out data/toy --min-rate 95 --min-nf-rate 95 "${TOY[@]}"
lake exe paclib compress --data data/toy --out data/toy-m1b --learned Paclib/Learned/Toy.lean "${TOY[@]}"
lake exe paclib extract --out data/slice --min-rate 90 --min-nf-rate 90 "${SLICE[@]}"
lake exe paclib compress --data data/slice --out data/slice-m1b --learned Paclib/Learned/Slice.lean "${SLICE[@]}"
lake build Paclib.Learned.Toy Paclib.Learned.Slice
