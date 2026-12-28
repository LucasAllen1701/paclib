/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.Perm.Cycle.Type`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Equiv _root_.Equiv.Perm _root_.Function in
/-- A permutation has index zero if and only if it is the identity. (abc-lean:
`Equiv.Perm.sum_cycleType_sub_one_eq_zero`) -/
theorem Equiv.Perm.sum_sub_one_map_cycleType_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {π : Perm α} :
    (π.cycleType.map (· - 1)).sum = 0 ↔ π = 1 := by
  rw [Multiset.sum_eq_zero_iff, Multiset.forall_mem_map_iff, ← cycleType_eq_zero,
    Multiset.eq_zero_iff_forall_notMem]
  exact forall₂_congr fun k hk =>
    iff_false_intro (Nat.sub_ne_zero_of_lt (one_lt_of_mem_cycleType hk))

/-- (Tau Ceti: `Equiv.Perm.parts_partition_eq_cycleType_iff`) -/
theorem Equiv.Perm.parts_partition_eq_cycleType_iff {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α} :
    σ.partition.parts = σ.cycleType ↔ σ.support = Finset.univ := by
  rw [Equiv.Perm.parts_partition, add_eq_left, ← Multiset.card_eq_zero, Multiset.card_replicate, Nat.sub_eq_zero_iff_le, ← Finset.card_eq_iff_eq_univ,
    (Finset.card_le_univ _).ge_iff_eq]

end Paclib
