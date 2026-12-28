/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Logic.Equiv.Option
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Logic.Equiv.Option`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Equiv in
/-- (Tau Ceti: `Nat.card_subtype_equiv_apply_eq`) -/
theorem Nat.card_subtype_equiv_apply_eq {α β : Type*} [Finite α]
    (hαβ : Nat.card α = Nat.card β) (a : α) (b : β) :
    Nat.card {e : α ≃ β // e a = b} = (Nat.card α - 1).factorial := by
  classical
  have h_card_pos : 0 < Nat.card α := Nat.card_pos_iff.2 ⟨⟨a⟩, ‹_›⟩
  have h_finite : Finite β := Nat.finite_of_card_ne_zero (by
    omega)
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let E : {e : α ≃ β // e a = b} ≃ ({x // x ≠ a} ≃ {y // y ≠ b}) :=
    ((equivCongr (optionSubtypeNe a) (Equiv.refl β)).symm.subtypeEquiv (fun e => by simp)).trans
      (optionSubtype b)
  have hb : Fintype.card {x // x ≠ a} = Fintype.card {y // y ≠ b} := by
    simpa [Fintype.card_subtype_compl, Nat.card_eq_fintype_card] using congrArg (· - 1) hαβ
  show Nat.card {e : α ≃ β // e a = b} = (Nat.card α - 1).factorial
  rw [Nat.card_congr E, Nat.card_eq_fintype_card,
    Fintype.card_equiv (Fintype.equivOfCardEq hb), Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype_compl]

end Paclib
