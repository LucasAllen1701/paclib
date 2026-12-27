/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Algebra.MvPolynomial.Basic`.
-/

namespace Paclib

open _root_.MvPolynomial
variable {σ R : Type*} [CommSemiring R] {p q : MvPolynomial σ R} {s : σ →₀ ℕ}

/-- Every monomial of a product is the product of a monomial of each factor. (crypto-notes:
`MvPolynomial.exists_add_of_mem_support_mul`) -/
theorem MvPolynomial.exists_add_of_mem_support_mul (h : s ∈ (p * q).support) : ∃ t ∈ p.support, ∃ u ∈ q.support, t + u = s := by
  classical exact Finset.mem_add.1 (support_mul p q h)

end Paclib
