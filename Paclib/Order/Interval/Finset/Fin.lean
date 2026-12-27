/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Interval.Finset.Fin`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `card_filter_rank_lt`, there for a permutation of `Fin n`) -/
theorem Equiv.card_filter_apply_lt_apply {α : Type*} [Fintype α] {n : ℕ} (e : α ≃ Fin n) (a : α) :
    Finset.card {b | e b < e a} = (e a : ℕ) := by
  rw [← Finset.card_map e.toEmbedding, Finset.map_filter, Finset.map_univ_equiv]
  simp [Finset.filter_gt_eq_Iio]

end Paclib
