/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Factorial.SuperFactorial`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- The superfactorial is positive.
(Tau Ceti: `Nat.superFactorial_pos`) -/
theorem Nat.superFactorial_pos (n : ℕ) : 0 < n.superFactorial := by
  rw [← Nat.prod_range_succ_factorial n]
  exact Nat.prod_factorial_pos _ id

end Paclib
