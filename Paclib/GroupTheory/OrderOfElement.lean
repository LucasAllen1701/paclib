/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.OrderOfElement`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (Tau Ceti: `pow_eq_neg_one_of_orderOf_eq_two_mul`) -/
theorem pow_eq_neg_one_of_orderOf_eq {R : Type*} [Ring R] [NoZeroDivisors R] {u : R} {m : ℕ} (hu : orderOf u = 2 * m) (hm : m ≠ 0) : u ^ m = -1 := by
  have h_sq : (u ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, ← hu, pow_orderOf_eq_one]
  have h_ne_one : u ^ m ≠ 1 := pow_ne_one_of_lt_orderOf hm (by omega)
  show u ^ m = -1
  exact (sq_eq_one_iff.1 h_sq).resolve_left h_ne_one

end Paclib
