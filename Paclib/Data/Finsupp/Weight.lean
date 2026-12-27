/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Data.Finsupp.Weight`.
-/

namespace Paclib

open _root_.MvPolynomial
variable {σ : Type*}

/-- (crypto-notes: `Finsupp.sum_id_eq_sum`) -/
theorem Finsupp.sum_id_eq_sum [Fintype σ] (s : σ →₀ ℕ) : (s.sum fun _ e => e) = ∑ i, s i := s.degree_eq_sum

end Paclib
