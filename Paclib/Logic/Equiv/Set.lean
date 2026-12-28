/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Set.Function
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Logic.Equiv.Set`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Equiv in
/-- (Tau Ceti: `Equiv.forall_apply_mem_iff_iff_mapsTo`) -/
theorem Equiv.forall_apply_mem_iff_iff_mapsTo {α β : Type*} (e : α ≃ β) (s : Set α) (t : Set β) :
    (∀ x, e x ∈ t ↔ x ∈ s) ↔ Set.MapsTo e s t ∧ Set.MapsTo e.symm t s :=
  ⟨fun h => ⟨fun x hx => (h x).mpr hx, fun y hy => (h _).mp (by rwa [apply_symm_apply])⟩,
    fun ⟨h, hsymm⟩ x => ⟨fun hx => by simpa using hsymm hx, fun hx => h hx⟩⟩

open _root_.Equiv in
/-- (Tau Ceti: `Equiv.bijOn_of_coe_eq`) -/
theorem Equiv.bijOn_of_coe_eq {α β : Type*} {s : Set α} {t : Set β} {g : α → β}
    (e : s ≃ t) (he : ∀ z : s, (e z : β) = g z) : Set.BijOn g s t := by
  have h_mk (x : α) (hx : x ∈ s) (y : α) (hy : y ∈ s) (hxy : g x = g y) : (⟨x, hx⟩ : { x : α // x ∈ s }) = ⟨y, hy⟩ :=
    e.injective (Subtype.ext ((he ⟨x, hx⟩).trans (hxy.trans (he ⟨y, hy⟩).symm)))
  have h_injOn (x : α) (hx : x ∈ s) (y : α) (hy : y ∈ s) (hxy : g x = g y) : x = y := congrArg Subtype.val (h_mk x hx y hy hxy)
  have h_mem_image_of_mem (y : β) (hy : y ∈ t) : y ∈ g '' s := ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).2, by rw [← he, e.apply_symm_apply]⟩
  show Set.BijOn g s t
  refine ⟨fun z hz => he ⟨z, hz⟩ ▸ (e ⟨z, hz⟩).2, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · exact h_injOn x hx y hy hxy
  · exact h_mem_image_of_mem y hy

end Paclib
