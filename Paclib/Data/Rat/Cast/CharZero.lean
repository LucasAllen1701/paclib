/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Rat.Cast.CharZero`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `Erdos327.unit_fraction_iff`, there over `ℚ`) -/
theorem Nat.exists_one_div_add_one_div_eq_iff {K : Type*} [Semifield K] [CharZero K] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ k : ℕ, (1 : K) / a + 1 / b = 1 / k) ↔ a + b ∣ a * b := by
  have ha' : (a : K) ≠ 0 := Nat.cast_ne_zero.2 ha
  have hb' : (b : K) ≠ 0 := Nat.cast_ne_zero.2 hb
  have h_mul_ne_zero : ((a * b : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero ha hb)
  have h_add_ne_zero : ((a + b : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h_add : (1 : K) / a + 1 / b = (a + b : ℕ) / (a * b : ℕ) := by
    push_cast
    field_simp
    ring
  have h_eq_iff (k : ℕ) (hk : k ≠ 0) : (1 : K) / a + 1 / b = 1 / k ↔ a * b = (a + b) * k := by
    rw [h_add, div_eq_div_iff h_mul_ne_zero (Nat.cast_ne_zero.2 hk), one_mul]
    exact_mod_cast eq_comm
  have h_ne_zero (k : ℕ) (h : (1 : K) / a + 1 / b = 1 / k) : k ≠ 0 := by
    rintro rfl
    exact div_ne_zero h_add_ne_zero h_mul_ne_zero (h_add.symm.trans (h.trans (by rw [Nat.cast_zero, div_zero])))
  have h_ne_zero' (k : ℕ) (h : a * b = (a + b) * k) : k ≠ 0 := by
    rintro rfl
    exact mul_ne_zero ha hb h
  show (∃ k : ℕ, (1 : K) / a + 1 / b = 1 / k) ↔ a + b ∣ a * b
  exact ⟨fun ⟨k, hk⟩ => ⟨k, (h_eq_iff k (h_ne_zero k hk)).1 hk⟩, fun ⟨k, hk⟩ => ⟨k, (h_eq_iff k (h_ne_zero' k hk)).2 hk⟩⟩

end Paclib
