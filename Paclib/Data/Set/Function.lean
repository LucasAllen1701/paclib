/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Set.Function
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Set.Function`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Set in
/-- (Tau Ceti: `Set.InjOn.union_of_disjoint_image`) -/
theorem Set.InjOn.union_of_disjoint_image {α β : Type*} {f : α → β} {s t : Set α} (hs : InjOn f s) (ht : InjOn f t)
    (h : Disjoint (f '' s) (f '' t)) : InjOn f (s ∪ t) :=
  (injOn_union h.of_image).2 ⟨hs, ht, fun _ hx _ hy hxy =>
    disjoint_left.1 h (mem_image_of_mem f hx) (hxy ▸ mem_image_of_mem f hy)⟩

open _root_.Set in
/-- A function is injective on a union if it is on each set and the images of the sets are disjoint. (For a family of sets, what
`Set.InjOn.union_of_disjoint_image` says for two) -/
theorem Set.InjOn.iUnion_of_pairwise_disjoint_image {ι α β : Type*} {f : α → β} {s : ι → Set α} (hs : ∀ i, InjOn f (s i))
    (h : Pairwise fun i j => Disjoint (f '' s i) (f '' s j)) : InjOn f (⋃ i, s i) := by
  have h_eq (i j : ι) (x y : α) (hx : x ∈ s i) (hy : y ∈ s j) (hxy : f x = f y) : i = j :=
    of_not_not fun hij => disjoint_left.1 (h hij) (mem_image_of_mem f hx) (hxy ▸ mem_image_of_mem f hy)
  show InjOn f (⋃ i, s i)
  intro x hx y hy hxy
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 hy
  exact hs i hi (h_eq i j x y hi hj hxy ▸ hj) hxy

open _root_.Set in
/-- (Tau Ceti: `Set.MapsTo.image_eq_of_involutive`) -/
theorem Set.MapsTo.image_eq_of_involutive {α : Type*} {f : α → α} {s : Set α} (hf : Function.Involutive f)
    (h : MapsTo f s s) : f '' s = s :=
  h.image_subset.antisymm fun x hx => ⟨f x, h hx, hf x⟩

open _root_.Set in
/-- (Tau Ceti: `Set.MapsTo.image_inter_eq_preimage_of_involutive`) -/
theorem Set.MapsTo.image_inter_eq_preimage_of_involutive {α : Type*} {t : Set α} {f : α → α} {s : Set α}
    (hf : Function.Involutive f) (h : MapsTo f s s) : f '' (s ∩ t) = s ∩ f ⁻¹' t := by
  have hs : f ⁻¹' s = s := by
    rw [← hf.image_eq_preimage_symm, Set.MapsTo.image_eq_of_involutive hf h]
  show f '' (s ∩ t) = s ∩ f ⁻¹' t
  rw [hf.image_eq_preimage_symm, preimage_inter, hs]

open _root_.Set _root_.Function in
/-- An injective function that fixes every point outside `K` maps `K` to itself.
(Tau Ceti: `Function.Injective.mapsTo_of_eq_self`) -/
theorem Function.Injective.mapsTo_of_eq_self {α : Type*} {f : α → α} (hf : Injective f) {K : Set α}
    (h : ∀ p ∉ K, f p = p) : MapsTo f K K := by
  have hs : SurjOn f Kᶜ Kᶜ := fun p hp => ⟨p, hp, h p hp⟩
  show MapsTo f K K
  simpa using hs.mapsTo_compl hf

open _root_.Set in
/-- (Tau Ceti: `injective_of_injOn_of_union_eq_univ`) -/
theorem Set.injective_of_injOn_of_union_eq_univ {X Y : Type*} {A B : Set X} {g : X → Y} {P : Y → Prop}
    (hAB : A ∪ B = univ) (hP : ∀ x, P (g x) ↔ x ∈ A) (hA : InjOn g A) (hB : InjOn g B) :
    Function.Injective g := by
  intro x y hxy
  have hxy' : x ∈ A ↔ y ∈ A := by
    rw [← hP, ← hP, hxy]
  have h_of_mem (hx : x ∈ A) : x = y := hA hx (hxy'.1 hx) hxy
  have h_of_notMem (hx : x ∉ A) : x = y :=
    hB (compl_subset_iff_union.mpr hAB hx) (compl_subset_iff_union.mpr hAB (hxy'.not.1 hx)) hxy
  show x = y
  by_cases hx : x ∈ A
  · exact h_of_mem hx
  · exact h_of_notMem hx

open _root_.Set in
/-- (Tau Ceti: `Set.eqOn_update_of_notMem`) -/
theorem Set.eqOn_update {α : Type*} [DecidableEq α] {β : Type*} {f : α → β} {a : α} {s : Set α}
    (ha : a ∉ s) (b : β) : Set.EqOn f (Function.update f a b) s :=
  fun _ hx => (Function.update_of_ne (ne_of_mem_of_not_mem hx ha) _ _).symm

open _root_.Set in
/-- (Tau Ceti: `Set.injOn_update_of_injOn_diff`) -/
theorem Set.injOn_update_of_injOn_diff {α β : Type*} [DecidableEq α] {G : α → β} {s : Set α}
    {a : α} {L : β} (hG : Set.InjOn G (s \ {a})) (hL : ∀ x ∈ s, x ≠ a → G x ≠ L) :
    Set.InjOn (Function.update G a L) s := by
  intro x hx y hy h
  have h_eq (h₁ : x = a) (h₂ : y = a) : x = y := by
    rw [h₁, h₂]
  have h' (h₁ : x = a) (h₂ : ¬y = a) : L = G y := by
    rwa [h₁, Function.update_self, Function.update_of_ne h₂] at h
  have h'_1 (h₁ : ¬x = a) (h₂ : y = a) : G x = L := by
    rwa [h₂, Function.update_self, Function.update_of_ne h₁] at h
  have h'_2 (h₁ : ¬x = a) (h₂ : ¬y = a) : G x = G y := by
    rwa [Function.update_of_ne h₁, Function.update_of_ne h₂] at h
  have h_of_eq_left (h₁ : x = a) (h₂ : ¬y = a) : x = y := (hL y hy h₂ (h' h₁ h₂).symm).elim
  have h_of_eq_right (h₁ : ¬x = a) (h₂ : y = a) : x = y := (hL x hx h₁ (h'_1 h₁ h₂)).elim
  have h_of_ne (h₁ : ¬x = a) (h₂ : ¬y = a) : x = y := hG ⟨hx, h₁⟩ ⟨hy, h₂⟩ (h'_2 h₁ h₂)
  show x = y
  by_cases h₁ : x = a <;> by_cases h₂ : y = a
  · exact h_eq h₁ h₂
  · exact h_of_eq_left h₁ h₂
  · exact h_of_eq_right h₁ h₂
  · exact h_of_ne h₁ h₂

end Paclib
