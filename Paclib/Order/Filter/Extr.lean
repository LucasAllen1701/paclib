/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.Filter.Extr
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Filter.Extr`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Set in
/-- (Tau Ceti: `isMinOn_sublevel_iff`) -/
theorem isMinOn_setOf_mem_and_le_iff {X β : Type*} [LinearOrder β] {f : X → β}
    {S : Set X} {u : X} {b : β} (hu : f u ≤ b) :
    IsMinOn f {x ∈ S | f x ≤ b} u ↔ IsMinOn f S u := by
  have h_mem_setOf_le_of_not_le (x : X) (hb : ¬f x ≤ b) : x ∈ {x | (fun x => f u ≤ f x) x} := hu.trans (le_of_not_ge hb)
  show IsMinOn f {x ∈ S | f x ≤ b} u ↔ IsMinOn f S u
  refine ⟨fun h x hx => ?_, fun h x hx => h hx.1⟩
  by_cases hb : f x ≤ b
  · exact h ⟨hx, hb⟩
  · exact h_mem_setOf_le_of_not_le x hb

open _root_.Set in
/-- (Tau Ceti: `isMaxOn_univ_iff_eq`) -/
theorem isMaxOn_univ_iff_eq {X β : Type*} [PartialOrder β] {f : X → β} {M : β} {s : X}
    (hle : ∀ t, f t ≤ M) (hM : ∃ d, f d = M) : IsMaxOn f univ s ↔ f s = M :=
  ⟨fun h => hM.elim fun d hd => le_antisymm (hle s) (hd ▸ h (mem_univ d)), fun h t _ => h ▸ hle t⟩

open _root_.Set in
/-- (Tau Ceti: `isMinOn_iff_eq_csInf`) -/
theorem BddBelow.isMinOn_iff {X β : Type*} [ConditionallyCompleteLattice β] {f : X → β}
    {S : Set X} {u : X} (hu : u ∈ S) (hb : BddBelow (f '' S)) :
    IsMinOn f S u ↔ f u = sInf (f '' S) :=
  ⟨fun h => ((h.isGLB hu).csInf_eq ⟨f u, u, hu, rfl⟩).symm,
    fun h _ hx => h ▸ csInf_le hb (mem_image_of_mem f hx)⟩

open _root_.Set in
/-- (Tau Ceti: `IsMinOn.minimizers_eq_sublevel`) -/
theorem IsMinOn.setOf_mem_and_isMinOn {X β : Type*} [Preorder β] {f : X → β}
    {S : Set X} {u : X} (h : IsMinOn f S u) (hu : u ∈ S) :
    {x ∈ S | IsMinOn f S x} = {x ∈ S | f x ≤ f u} := by
  ext x
  exact ⟨fun hx => ⟨hx.1, hx.2 hu⟩,
    fun hx => ⟨hx.1, fun y hy => hx.2.trans (h hy)⟩⟩

end Paclib
