/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.
-/
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Int.CardIntervalMod`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `Int.card_Ico_filter_modEq_of_dvd`, there from `0`) -/
theorem Int.card_filter_Ico_add_mul_modEq {r : ℤ} (hr : 0 < r) (a v : ℤ) (n : ℕ) :
    Finset.card {x ∈ Finset.Ico a (a + r * n) | x ≡ v [ZMOD r]} = n := by
  have hr' : (r : ℚ) ≠ 0 := Int.cast_ne_zero.2 hr.ne'
  have h_div : (((a + r * n : ℤ) : ℚ) - v) / r = ((a : ℚ) - v) / r + n := by
    push_cast
    field_simp
    ring
  have h_ceil : ⌈(((a + r * n : ℤ) : ℚ) - v) / r⌉ = ⌈((a : ℚ) - v) / r⌉ + n := by
    rw [h_div, Int.ceil_add_natCast]
  have h_card : (Finset.card {x ∈ Finset.Ico a (a + r * n) | x ≡ v [ZMOD r]} : ℤ) = n := by
    rw [Int.Ico_filter_modEq_card a (a + r * n) hr v, h_ceil, add_sub_cancel_left, max_eq_left (Int.natCast_nonneg n)]
  show Finset.card {x ∈ Finset.Ico a (a + r * n) | x ≡ v [ZMOD r]} = n
  exact_mod_cast h_card

end Paclib
