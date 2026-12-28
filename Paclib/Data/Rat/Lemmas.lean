/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Rat.Lemmas`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Rat in
/-- The denominator of a rational number `x` divides `N` if and only if `N x` is an integer.
(abc-lean: `Rat.den_dvd_iff_exists_intCast_eq`) -/
theorem Rat.den_dvd_iff {x : ℚ} {N : ℕ} :
    x.den ∣ N ↔ ∃ z : ℤ, z = N * x := by
  have h_mul_num (z : ℤ) (hz : (z : ℚ) = N * x) : N * x.num = x.den * z := by
    qify
    grind [x.mul_den_eq_num]
  have h_exists (c : ℕ) : ∃ z : ℤ, (z : ℚ) = (x.den * c : ℕ) * x :=
    ⟨c * x.num, by simp [mul_comm _ (c : ℚ), mul_assoc]⟩
  have h_den_dvd (z : ℤ) (hz : (z : ℚ) = N * x) : x.den ∣ N := by
    exact_mod_cast x.isCoprime_num_den.symm.dvd_of_dvd_mul_right ⟨z, h_mul_num z hz⟩
  show x.den ∣ N ↔ ∃ z : ℤ, z = N * x
  constructor
  · rintro ⟨c, rfl⟩
    exact h_exists c
  · exact fun ⟨z, hz⟩ => h_den_dvd z hz

end Paclib
