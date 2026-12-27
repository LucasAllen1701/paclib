/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.RingTheory.PowerSeries.Substitution`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `coeff_subst_exp`, there for the exponential series over `ℚ`) -/
theorem PowerSeries.coeff_subst_eq_sum_range {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {b : PowerSeries S}
    (hb : b.constantCoeff = 0) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f.subst b) = ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f • PowerSeries.coeff n (b ^ k) := by
  have h_coeff_eq_zero (k : ℕ) (hk : n < k) : PowerSeries.coeff n (b ^ k) = 0 := by
    obtain ⟨c, rfl⟩ := PowerSeries.X_dvd_iff.2 hb
    rw [mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right hk.not_ge]
  have h_support : (Function.support fun k => PowerSeries.coeff k f • PowerSeries.coeff n (b ^ k)) ⊆ Finset.range (n + 1) :=
    fun k hk => by
      by_contra h
      exact hk (by simp [h_coeff_eq_zero k (by simpa using h)])
  show PowerSeries.coeff n (f.subst b) = ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f • PowerSeries.coeff n (b ^ k)
  rw [PowerSeries.coeff_subst' (.of_constantCoeff_zero' hb), finsum_eq_sum_of_support_subset _ h_support]

end Paclib
