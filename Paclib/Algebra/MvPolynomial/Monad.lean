/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Algebra.MvPolynomial.Monad`.
-/

namespace Paclib

open _root_.MvPolynomial
variable {σ τ R : Type*} [CommSemiring R] {e : ℕ}

/-- Degrees multiply under substitution. (crypto-notes: `MvPolynomial.totalDegree_bind₁_le`) -/
theorem MvPolynomial.totalDegree_bind₁_le_totalDegree_mul {q : σ → MvPolynomial τ R} (h : ∀ i, (q i).totalDegree ≤ e) (p : MvPolynomial σ R) :
    (bind₁ q p).totalDegree ≤ p.totalDegree * e := by
  refine totalDegree_finsetSum_le fun s hs => (totalDegree_mul ..).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd ..).trans <| (Finset.sum_le_sum fun i _ => (totalDegree_pow ..).trans <|
    Nat.mul_le_mul_left _ (h i)).trans ?_
  rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right e (le_totalDegree hs)

end Paclib
