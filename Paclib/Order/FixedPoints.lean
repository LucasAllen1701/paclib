/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2026 Thomas Waring.
-/
import Mathlib.Order.FixedPoints
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.FixedPoints`

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (CSLib: `nextFixed_bot_coe`) -/
theorem OrderHom.coe_nextFixed_bot {α : Type*} [CompleteLattice α] (f : α →o α) : (f.nextFixed ⊥ bot_le : α) = f.lfp :=
  congrArg OrderHom.lfp (bot_sup_eq f)

/-- (CSLib: `prevFixed_top_coe`) -/
theorem OrderHom.coe_prevFixed_top {α : Type*} [CompleteLattice α] (f : α →o α) : (f.prevFixed ⊤ le_top : α) = f.gfp :=
  congrArg OrderHom.gfp (top_inf_eq f)

/-- (CSLib: `nextFixed_le_of_map_le`) -/
theorem OrderHom.coe_nextFixed_le {α : Type*} [CompleteLattice α] (f : α →o α) {x y : α} (hx : x ≤ f x) (hxy : x ≤ y)
    (hy : f y ≤ y) : (f.nextFixed x hx : α) ≤ y :=
  OrderHom.lfp_le _ (sup_le hxy hy)

/-- (CSLib: `le_prevFixed_of_map_ge`) -/
theorem OrderHom.le_coe_prevFixed {α : Type*} [CompleteLattice α] (f : α →o α) {x y : α} (hx : f x ≤ x) (hxy : y ≤ x)
    (hy : y ≤ f y) : y ≤ f.prevFixed x hx :=
  OrderHom.le_gfp _ (le_inf hxy hy)

/-- Induction for the next fixed point. (CSLib: `nextFixed_induction`) -/
theorem OrderHom.nextFixed_induction {α : Type*} [CompleteLattice α] (f : α →o α) {x : α} (hx : x ≤ f x) {p : α → Prop}
    (base : p x) (step : ∀ a, p a → x ≤ a → a ≤ f.nextFixed x hx → p (f a)) (h_sSup : ∀ s, (∀ a ∈ s, p a) → p (sSup s)) :
    p (f.nextFixed x hx) := by
  set s := {a | x ≤ a ∧ a ≤ f.nextFixed x hx ∧ p a} with hs
  have h_le_sSup : x ≤ sSup s := le_sSup ⟨le_rfl, f.le_nextFixed hx, base⟩
  have h_sSup_le : sSup s ≤ f.nextFixed x hx := sSup_le fun _ ha => ha.2.1
  have h_map_mem : f (sSup s) ∈ s := ⟨hx.trans (f.mono h_le_sSup), (f.mono h_sSup_le).trans (f.nextFixed x hx).2.le,
    step _ (h_sSup s fun _ ha => ha.2.2) h_le_sSup h_sSup_le⟩
  have h_eq : (f.nextFixed x hx : α) = sSup s := (OrderHom.coe_nextFixed_le f hx h_le_sSup (le_sSup h_map_mem)).antisymm h_sSup_le
  show p (f.nextFixed x hx)
  exact h_eq ▸ h_sSup s fun _ ha => ha.2.2

/-- (CSLib: `prevFixed_induction`) -/
theorem OrderHom.prevFixed_induction {α : Type*} [CompleteLattice α] (f : α →o α) {x : α} (hx : f x ≤ x) {p : α → Prop}
    (base : p x) (step : ∀ a, p a → a ≤ x → f.prevFixed x hx ≤ a → p (f a)) (h_sInf : ∀ s, (∀ a ∈ s, p a) → p (sInf s)) :
    p (f.prevFixed x hx) :=
  OrderHom.nextFixed_induction f.dual hx base step h_sInf

end Paclib
