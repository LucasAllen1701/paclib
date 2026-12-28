/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Sum.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Sum.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Function in
/-- (Tau Ceti: `Function.Injective.sumElim_comp`) -/
theorem Function.Injective.sumElim_comp_comp_injective {α α' β β' : Type*} {γ : Sort*} {f : α → γ} {g : β → γ} (h : Injective (Sum.elim f g)) {e₁ : α' → α} {e₂ : β' → β}
    (he₁ : Injective e₁) (he₂ : Injective e₂) : Injective (Sum.elim (f ∘ e₁) (g ∘ e₂)) := by
  rw [← Sum.elim_comp_map]
  exact h.comp (he₁.sumMap he₂)

open _root_.Function in
/-- (Tau Ceti: `Function.Injective.sumElim_of_isEmpty`) -/
theorem Function.Injective.sumElim_of_isEmpty {α β : Type*} {γ : Sort*} {f : α → γ} [IsEmpty β] (hf : Injective f) (g : β → γ) :
    Injective (Sum.elim f g) :=
  hf.sumElim (injective_of_subsingleton g) fun _ b => isEmptyElim b

end Paclib
