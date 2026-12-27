/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.
-/
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Set.Card`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- The multiples of `c` below `n`. (formal-conjectures: `Nat.image_mul_two_Iio`, there for `c = 2`) -/
theorem Nat.image_const_mul_Iio_add_sub_one_div {c : ℕ} (hc : 0 < c) (n : ℕ) :
    (c * ·) '' Set.Iio ((n + c - 1) / c) = {m | c ∣ m} ∩ Set.Iio n := by
  have h_mul_lt_iff (m : ℕ) : m < (n + c - 1) / c ↔ c * m < n := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hc, add_mul, mul_comm m c]; omega
  show (c * ·) '' Set.Iio ((n + c - 1) / c) = {m | c ∣ m} ∩ Set.Iio n
  exact Set.ext fun m => ⟨fun ⟨k, hk, h⟩ => h ▸ ⟨dvd_mul_right c k, (h_mul_lt_iff k).1 hk⟩,
    fun ⟨⟨k, hk⟩, h⟩ => ⟨k, (h_mul_lt_iff k).2 (hk ▸ h), hk.symm⟩⟩

/-- (formal-conjectures: `Nat.ncard_multiples_Iio`) -/
theorem Nat.ncard_setOf_dvd_inter_Iio {c : ℕ} (hc : 0 < c) (n : ℕ) :
    ({m | c ∣ m} ∩ Set.Iio n).ncard = (n + c - 1) / c := by
  rw [← Nat.image_const_mul_Iio_add_sub_one_div hc, Set.ncard_image_of_injective _ (mul_right_injective₀ hc.ne'),
    ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]

end Paclib
