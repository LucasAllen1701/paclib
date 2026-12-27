/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2025 Thomas Waring.
-/
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Logic.Relation`

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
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

end Paclib
