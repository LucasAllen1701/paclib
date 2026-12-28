/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Real.Sign
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Real.Sign`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Real in
/-- (Tau Ceti: `Real.abs_sign_le_one`) -/
theorem Real.abs_sign_le_one (r : ℝ) : |sign r| ≤ 1 := by
  rcases sign_apply_eq r with h | h | h <;> simp [h]

end Paclib
