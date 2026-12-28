/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.MinMax
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Logic.Equiv.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Equiv in
/-- (Tau Ceti: `Equiv.swap_min_max`) -/
theorem Equiv.swap_min_max {α : Type*} [LinearOrder α] (a b : α) :
    swap (min a b) (max a b) = swap a b := by
  have h_of_le (h : a ≤ b) : swap (min a b) (max a b) = swap a b := by
    rw [min_eq_left h, max_eq_right h]
  have h_swap_inf_sup (h : b ≤ a) : swap (min a b) (max a b) = swap a b := by
    rw [min_eq_right h, max_eq_left h, swap_comm]
  show swap (min a b) (max a b) = swap a b
  rcases le_total a b with h | h
  · exact h_of_le h
  · exact h_swap_inf_sup h

open _root_.Equiv in
/-- (Tau Ceti: `Equiv.piCongrLeft_trans`) -/
theorem Equiv.trans_piCongrLeft_piCongrLeft {α β γ : Sort*} (P : γ → Sort*) (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (piCongrLeft (fun b => P (e₂ b)) e₁).trans (piCongrLeft P e₂) =
      piCongrLeft P (e₁.trans e₂) :=
  symm_bijective.injective <| Equiv.ext fun _ => funext fun _ => (rfl)

end Paclib
