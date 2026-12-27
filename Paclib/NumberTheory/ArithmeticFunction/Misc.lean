/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.NumberTheory.ArithmeticFunction.Misc`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `Nat.sigma_one_sub_self`, there for `k = 1`) -/
theorem ArithmeticFunction.sigma_sub_pow (k n : ℕ) : ArithmeticFunction.sigma k n - n ^ k = ∑ d ∈ n.properDivisors, d ^ k := by
  have h_sum_divisors_zero_sub : ∑ d ∈ Nat.divisors 0, d ^ k - 0 ^ k = ∑ d ∈ Nat.properDivisors 0, d ^ k := by
    simp
  have h_sum_divisors_sub (hn : n ≠ 0) : ∑ d ∈ n.divisors, d ^ k - n ^ k = ∑ d ∈ n.properDivisors, d ^ k := by
    rw [← Nat.insert_self_properDivisors hn, Finset.sum_insert Nat.self_notMem_properDivisors, Nat.add_sub_cancel_left]
  show ArithmeticFunction.sigma k n - n ^ k = ∑ d ∈ n.properDivisors, d ^ k
  rw [ArithmeticFunction.sigma_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · exact h_sum_divisors_zero_sub
  · exact h_sum_divisors_sub hn

end Paclib
