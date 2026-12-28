/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Interval.Set.ProjIcc`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Set in
/-- (Tau Ceti: `Set.eq_of_coe_projIcc_eq`) -/
theorem Set.eq_of_coe_projIcc_eq {α : Type*} [LinearOrder α] {a b s t : α} {h : a ≤ b} (hst : (projIcc a b h t : α) = s) (hs : s ∈ Ioo a b) : t = s := by
  have h_left_eq (ht : t < a) : a = s := by
    rwa [projIcc_of_le_left _ ht.le] at hst
  have h_right_eq (ht : b < t) : b = s := by
    rwa [projIcc_of_right_le _ ht.le] at hst
  have ht : t ∈ Icc a b := by
    refine ⟨not_lt.1 fun ht => hs.1.ne ?_, not_lt.1 fun ht => hs.2.ne' ?_⟩
    · exact h_left_eq ht
    · exact h_right_eq ht
  show t = s
  rwa [projIcc_of_mem _ ht] at hst

end Paclib
