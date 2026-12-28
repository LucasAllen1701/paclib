/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.MinMax
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.MinMax`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (Tau Ceti: `TauCeti.min_apply_min_max` and `TauCeti.max_apply_min_max`, there for `min` and `max`) -/
theorem apply_min_apply_max {α β γ : Type*} [LinearOrder α] (op : β → β → γ) (hop : ∀ x y, op x y = op y x) (f : α → β) (a b : α) :
    op (f (min a b)) (f (max a b)) = op (f a) (f b) := by
  have h_of_le (h : a ≤ b) : op (f (min a b)) (f (max a b)) = op (f a) (f b) := by
    rw [min_eq_left h, max_eq_right h]
  have h_inf_sup (h : b ≤ a) : op (f (min a b)) (f (max a b)) = op (f a) (f b) := by
    rw [min_eq_right h, max_eq_left h, hop]
  show op (f (min a b)) (f (max a b)) = op (f a) (f b)
  rcases le_total a b with h | h
  · exact h_of_le h
  · exact h_inf_sup h

end Paclib
