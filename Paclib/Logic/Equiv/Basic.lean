/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic
import Paclib.Order.MinMax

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
    swap (min a b) (max a b) = swap a b :=
  apply_min_apply_max swap swap_comm id a b

open _root_.Equiv in
/-- (Tau Ceti: `Equiv.piCongrLeft_trans`) -/
theorem Equiv.trans_piCongrLeft_piCongrLeft {α β γ : Sort*} (P : γ → Sort*) (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (piCongrLeft (fun b => P (e₂ b)) e₁).trans (piCongrLeft P e₂) =
      piCongrLeft P (e₁.trans e₂) :=
  symm_bijective.injective <| Equiv.ext fun _ => funext fun _ => (rfl)

end Paclib
