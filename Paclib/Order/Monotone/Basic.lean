/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Monotone.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Function _root_.Set in
/-- (Tau Ceti: `StrictMonoOn.update`) -/
theorem StrictMonoOn.update {α β : Type*} [Preorder α] [Preorder β] [DecidableEq α] {f : α → β}
    {s : Set α} {a : α} (hf : StrictMonoOn f (s \ {a})) {b : β}
    (hlt : ∀ t ∈ s, t < a → f t < b) (hgt : ∀ t ∈ s, a < t → b < f t) :
    StrictMonoOn (update f a b) s := by
  intro x hx y hy hxy
  have h_update_lt_update_of_eq (hxa : x = a) : Function.update f a b x < Function.update f a b y := by
    subst hxa
    rw [update_self, update_of_ne hxy.ne']
    exact hgt y hy hxy
  have h_update_lt_update (hxa : ¬x = a) (hya : y = a) : Function.update f a b x < Function.update f a b y := by
    subst hya
    rw [update_self, update_of_ne hxa]
    exact hlt x hx hxy
  show Function.update f a b x < Function.update f a b y
  by_cases hxa : x = a
  · exact h_update_lt_update_of_eq hxa
  by_cases hya : y = a
  · exact h_update_lt_update hxa hya
  rw [update_of_ne hxa, update_of_ne hya]
  exact hf ⟨hx, hxa⟩ ⟨hy, hya⟩ hxy

end Paclib
