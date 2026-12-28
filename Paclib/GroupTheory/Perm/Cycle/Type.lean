/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.Perm.Cycle.Type`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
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

end Paclib
