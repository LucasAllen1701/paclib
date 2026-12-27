/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.
-/
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Factorization.Defs`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `prod_primeFactors_factorization_apply`, there for the prime factors of `n`) -/
theorem Nat.factorization_prod_pow_apply {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (f : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ s, q ^ f q).factorization p = if p ∈ s then f p else 0 := by
  rw [Nat.factorization_prod fun q hq => pow_ne_zero _ (hs q hq).ne_zero, Finset.sum_apply',
    Finset.sum_congr rfl fun q hq => by rw [(hs q hq).factorization_pow, Finsupp.single_apply]]
  simp

end Paclib
