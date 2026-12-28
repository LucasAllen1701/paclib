/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.WellFounded
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.WellFounded`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Relation in
/-- Choice along a well-founded relation, when the condition on a value looks only at the values below it.
(Tau Ceti: `WellFounded.exists_forall_of_forall_exists`) -/
theorem WellFounded.exists_forall_of_forall_exists {α : Type*} {X : α → Sort*} [∀ x, Nonempty (X x)]
    {r : α → α → Prop} (hr : WellFounded r) (V : (∀ x, X x) → ∀ x, X x → Prop)
    (hV : ∀ ⦃x v⦄ ⦃F F' : ∀ x, X x⦄, (∀ y, r y x → F y = F' y) → V F x v → V F' x v)
    (hex : ∀ x (F : ∀ x, X x), (∀ y, r y x → V F y (F y)) → ∃ v, V F x v) :
    ∃ G : ∀ x, X x, ∀ x, V G x (G x) := by
  classical
  let F (x : α) (IH : ∀ y, TransGen r y x → X y) : ∀ y, X y := fun y =>
    if hy : TransGen r y x then IH y hy else Classical.arbitrary (X y)
  let step (x : α) (IH : ∀ y, TransGen r y x → X y) : X x :=
    if hc : ∀ y, r y x → V (F x IH) y (F x IH y) then (hex x _ hc).choose
    else Classical.arbitrary (X x)
  have hF (x : α) : ∀ y, TransGen r y x → F x (fun y _ => hr.transGen.fix step y) y = hr.transGen.fix step y :=
    fun y hy => dite_eq_left hy
  have hc (x : α)
      (ih : ∀ (y : α), TransGen r y x → V ((WellFounded.transGen hr).fix step) y ((WellFounded.transGen hr).fix step y)) :
      ∀ y, r y x → V (F x fun y _ => hr.transGen.fix step y) y (F x (fun y _ => hr.transGen.fix step y) y) :=
    fun y hy => by
      rw [hF x y (.single hy)]
      exact hV (fun z hz => (hF x z (.head hz (.single hy))).symm) (ih y (.single hy))
  show ∃ G, ∀ (x : α), V G x (G x)
  refine ⟨hr.transGen.fix step, fun x => hr.transGen.induction
    (C := fun x => V (hr.transGen.fix step) x (hr.transGen.fix step x)) x fun x ih => ?_⟩
  rw [hr.transGen.fix_eq step x]
  dsimp only [step]
  rw [dite_eq_left (hc x ih)]
  exact hV (fun y hy => hF x y (.single hy)) (hex x _ (hc x ih)).choose_spec

end Paclib
