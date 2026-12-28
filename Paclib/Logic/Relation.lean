/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2025 Thomas Waring.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Logic.Relation`

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Relation in
/-- (CSLib: `WellFounded.iff_transGen`) -/
theorem Relation.wellFounded_transGen_iff {α : Type*} {r : α → α → Prop} : WellFounded (TransGen r) ↔ WellFounded r :=
  ⟨fun h => Subrelation.wf .single h, WellFounded.transGen⟩

open _root_.Relation in
/-- (CSLib: `comp_le_comp`) -/
theorem Relation.comp_mono {α β γ : Type*} {r r' : α → β → Prop} {s s' : β → γ → Prop} (hr : r ≤ r') (hs : s ≤ s') :
    Comp r s ≤ Comp r' s' := fun _ _ ⟨b, hab, hbc⟩ => ⟨b, hr _ b hab, hs b _ hbc⟩

open _root_.Relation in
/-- (CSLib: `reflTransGen_mono_closed`) -/
theorem Relation.reflTransGen_congr {α : Type*} {r s : α → α → Prop} (h : r ≤ s) (h' : s ≤ ReflTransGen r) :
    ReflTransGen r = ReflTransGen s :=
  (ReflTransGen.mono h).antisymm (reflTransGen_closed h')

open _root_.Relation in
/-- (CSLib: `Equivalence.join_reflTransGen_le`) -/
theorem Equivalence.join_reflTransGen_le {α : Type*} {r s : α → α → Prop} (hs : Equivalence s) (h : r ≤ s) :
    Join (ReflTransGen r) ≤ s :=
  have := hs.isEquiv
  join_le_of_equivalence_of_le hs (reflTransGen_le_of_le h)

open _root_.Relation in
/-- Everything is reachable from everything if and only if every proper nonempty set can be left.
(Tau Ceti: `Relation.forall_reflTransGen_iff`) -/
theorem Relation.forall_reflTransGen_iff {α : Type*} (r : α → α → Prop) :
    (∀ i j, Relation.ReflTransGen r i j) ↔
      ∀ s : Set α, s.Nonempty → s ≠ Set.univ → ∃ i ∈ s, ∃ j ∉ s, r i j := by
  have h_mem {s : Set α} (hs : ∀ i ∈ s, ∀ j, r i j → j ∈ s) {x y : α} (h : ReflTransGen r x y) (hx : x ∈ s) : y ∈ s := by
    induction h with
    | refl => exact hx
    | tail _ hbc ih => exact hs _ ih _ hbc
  have h_mp (h : ∀ i j, ReflTransGen r i j) (s : Set α) (hs : s.Nonempty) (hs' : s ≠ Set.univ) : ∃ i ∈ s, ∃ j ∉ s, r i j := by
    by_contra! hr
    exact hs' (Set.eq_univ_of_forall fun y =>
      h_mem (fun i hi j hij => by_contra fun hj => hr i hi j hj hij) (h hs.some y) hs.some_mem)
  have h_mpr (h : ∀ s : Set α, s.Nonempty → s ≠ Set.univ → ∃ i ∈ s, ∃ j ∉ s, r i j) (i j : α) : ReflTransGen r i j := by
    by_contra hij
    obtain ⟨a, ha, b, hb, hab⟩ := h {k | ReflTransGen r i k} ⟨i, .refl⟩ ((Set.ne_univ_iff_exists_notMem _).2 ⟨j, hij⟩)
    exact hb (.tail ha hab)
  show (∀ i j, ReflTransGen r i j) ↔ ∀ s : Set α, s.Nonempty → s ≠ Set.univ → ∃ i ∈ s, ∃ j ∉ s, r i j
  exact ⟨h_mp, h_mpr⟩

open _root_.Relation in
/-- (Tau Ceti: `Relation.eqvGen_iff_of_forall_symmGen_iff`) -/
theorem Relation.eqvGen_congr {α : Type*} {r r' : α → α → Prop} {x : α}
    (h : ∀ y, EqvGen r x y → ∀ z, SymmGen r y z ↔ SymmGen r' y z) {y : α} :
    EqvGen r x y ↔ EqvGen r' x y := by
  have h_symmGen_iff : ∀ y, ReflTransGen (SymmGen r) x y → ∀ z, SymmGen r y z ↔ SymmGen r' y z := by
    simpa only [← EqvGen.reflTransGen_symmGen] using h
  have h_reflTransGen_symmGen {b c : α} (hab : ReflTransGen (SymmGen r) x b) (hbc : SymmGen r b c) (ih : ReflTransGen (SymmGen r') x b) :
      ReflTransGen (SymmGen r') x c :=
    ih.tail ((h_symmGen_iff _ hab _).1 hbc)
  have h_mp {z : α} (hz : ReflTransGen (SymmGen r) x z) : ReflTransGen (SymmGen r') x z := by
    induction hz with
    | refl => exact .refl
    | tail hab hbc ih => exact h_reflTransGen_symmGen hab hbc ih
  have h_symmGen_reflTransGen {b c : α} (hbc : SymmGen r' b c) (ih : ReflTransGen (SymmGen r) x b) : ReflTransGen (SymmGen r) x c :=
    ih.tail ((h_symmGen_iff _ ih _).2 hbc)
  have h_mpr {z : α} (hz : ReflTransGen (SymmGen r') x z) : ReflTransGen (SymmGen r) x z := by
    induction hz with
    | refl => exact .refl
    | tail _ hbc ih => exact h_symmGen_reflTransGen hbc ih
  show EqvGen r x y ↔ EqvGen r' x y
  simpa only [← EqvGen.reflTransGen_symmGen] using (⟨h_mp, h_mpr⟩ : ReflTransGen (SymmGen r) x y ↔ ReflTransGen (SymmGen r') x y)

end Paclib
