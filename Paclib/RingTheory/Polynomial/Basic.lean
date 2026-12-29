/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.RingTheory.Polynomial.Basic`.
-/

namespace Paclib

open _root_.Polynomial Finset
variable {R : Type*}

/-- (crypto-notes: `Polynomial.natDegree_lt_of_mem_degreeLT`) -/
theorem Polynomial.natDegree_lt [Semiring R] {n : ℕ} {p : R[X]} (h : p ∈ degreeLT R n) (hp : p ≠ 0) :
    p.natDegree < n := (natDegree_lt_iff_degree_lt hp).2 (mem_degreeLT.1 h)

/-- (crypto-notes: `Polynomial.degreeLTEquiv_apply`) -/
theorem Polynomial.degreeLTEquiv_apply [Semiring R] {n : ℕ} (p : degreeLT R n) (i : Fin n) : degreeLTEquiv R n p i = p.1.coeff i := rfl

/-- (crypto-notes: `Polynomial.eval_degreeLTEquiv_symm`) -/
theorem Polynomial.eval_coe_degreeLTEquiv_symm [Semiring R] {n : ℕ} (c : Fin n → R) (x : R) :
    ((degreeLTEquiv R n).symm c : R[X]).eval x = ∑ i : Fin n, c i * x ^ (i : ℕ) := by
  simp [degreeLTEquiv, eval_finsetSum]

/-- Let `S` be a submonoid with `S + I ⊆ S`. A monic polynomial whose other coefficients are in `I` sends `S` to itself. -/
theorem Polynomial.Monic.eval_mem [CommSemiring R] {p : R[X]} (hp : p.Monic) {S : Submonoid R} {I : Ideal R}
    (hS : ∀ s ∈ S, ∀ i ∈ I, s + i ∈ S) (hI : ∀ k < p.natDegree, p.coeff k ∈ I) {t : R} (ht : t ∈ S) : p.eval t ∈ S := by
  rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, add_comm]
  exact hS _ (pow_mem ht _) _ (sum_mem fun k hk => I.mul_mem_right _ (hI k (Finset.mem_range.1 hk)))

end Paclib
