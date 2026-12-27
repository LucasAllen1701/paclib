/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2026 John Jennings.
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Polynomial.Eval.Defs`

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (CSLib: `Polynomial.monotone_eval`) -/
theorem Polynomial.eval_monotone {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] [CanonicallyOrderedAdd R]
    (p : Polynomial R) : Monotone fun x => p.eval x := by
  have h_eval (x : R) : p.eval x = ∑ i ∈ p.support, p.coeff i * x ^ i := Polynomial.eval_eq_sum
  show Monotone fun x => p.eval x
  exact fun a b hab => (h_eval a).trans_le ((Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hab i) zero_le).trans_eq (h_eval b).symm)

end Paclib
