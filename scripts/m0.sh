#!/usr/bin/env bash
# Run the M0 round-trip measurement on the toy corpus and the Mathlib slice (SPEC §6, §8).
# Needs the Mathlib build cache: run `lake exe cache get` once first.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake exe paclib extract --no-nf --out data/toy --min-rate 95 \
  ToyCorpus.Logic ToyCorpus.Nat ToyCorpus.List ToyCorpus.Shared
lake exe paclib extract --no-nf --out data/slice --min-rate 90 \
  Mathlib.Order.Lattice Mathlib.Logic.Relation Mathlib.Algebra.Group.Basic
