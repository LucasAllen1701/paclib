/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.SymmDiff
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.SymmDiff`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open scoped symmDiff in
/-- (Tau Ceti: `inf_symmDiff_le_symmDiff_sup_symmDiff`) -/
theorem inf_symmDiff_le_symmDiff_sup_symmDiff {α : Type*} [GeneralizedCoheytingAlgebra α] {a b c : α} : (a ⊓ b) ∆ c ≤ a ∆ c ⊔ b ∆ c := by
  rw [symmDiff_def, sdiff_inf]
  exact sup_le (le_sup_of_le_left <| le_sup_of_le_left <| sdiff_le_sdiff_right inf_le_left)
    (sup_le_sup le_sup_right le_sup_right)

end Paclib
