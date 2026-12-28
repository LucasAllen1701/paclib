/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Filter.Cofinite`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Filter in
/-- (formal-conjectures: `cofinite_eq_atTop`, there also with a successor order) -/
theorem Filter.cofinite_eq_atTop {α : Type*} [LinearOrder α] [LocallyFiniteOrderBot α] [NoMaxOrder α] :
    (cofinite : Filter α) = atTop := by
  have h_cofinite_le : (cofinite : Filter α) ≤ atTop := le_iInf fun a => le_principal_iff.2
    ((Set.finite_Iio a).subset fun b hb => not_le.1 hb)
  show (cofinite : Filter α) = atTop
  exact h_cofinite_le.antisymm atTop_le_cofinite

open _root_.Filter in
/-- (Tau Ceti: `Filter.Tendsto.exists_gt_forall_le`) -/
theorem Filter.Tendsto.exists_lt_and_forall_le {α β : Type*} {f : α → β} [LinearOrder β] [NoMaxOrder β] (hf : Tendsto f cofinite atTop)
    {b : β} (hb : ∀ a, b < f a) : ∃ c, b < c ∧ ∀ a, c ≤ f a := by
  have h_of_nonempty [Nonempty α] : ∃ c, b < c ∧ ∀ a, c ≤ f a := by
    obtain ⟨a₀, ha₀⟩ := hf.exists_forall_le
    exact ⟨f a₀, hb a₀, ha₀⟩
  show ∃ c, b < c ∧ ∀ a, c ≤ f a
  cases isEmpty_or_nonempty α
  · obtain ⟨c, hc⟩ := exists_gt b
    exact ⟨c, hc, isEmptyElim⟩
  · exact h_of_nonempty

open _root_.Filter in
/-- (Tau Ceti: `Filter.Tendsto.extend_cofinite`) -/
theorem Filter.Tendsto.extend_cofinite {α β : Type*} {γ : Type*} {l : Filter γ} {φ : α → γ} (hφ : Tendsto φ cofinite l)
    (f : α → β) {e : γ} (he : pure e ≤ l) :
    Tendsto (Function.extend f φ fun _ => e) cofinite l := by
  classical
  have h_extend_apply {b : β} (h : ∃ a, f a = b) : Function.extend f φ (fun _ => e) b = φ h.choose := by
    rw [Function.extend_def, dif_pos h]
  have h_exists {s : Set γ} {b : β} (hs : e ∈ s) (hb : Function.extend f φ (fun _ => e) b ∉ s) : ∃ a, f a = b := by
    by_contra h
    exact hb (by rwa [Function.extend_apply' _ _ _ h])
  have h_mem_image {s : Set γ} {b : β} (hb : Function.extend f φ (fun _ => e) b ∉ s) (h : ∃ a, f a = b) : b ∈ f '' (φ ⁻¹' s)ᶜ :=
    ⟨h.choose, fun hs => hb (h_extend_apply h ▸ hs), h.choose_spec⟩
  show Tendsto (Function.extend f φ fun _ => e) cofinite l
  exact fun s hs => mem_map.2 (mem_cofinite.2 (((mem_cofinite.1 (hφ hs)).image f).subset fun b hb =>
    h_mem_image hb (h_exists (he hs) hb)))

open _root_.Filter _root_.Set in
/-- A countable family that tends to `l` can be written as a sequence that tends to `l`.
(Tau Ceti: `Filter.Tendsto.exists_seq_tendsto_range_subset`) -/
theorem Filter.Tendsto.exists_seq_tendsto_range_subset {ι α : Type*} [Countable ι] {g : ι → α}
    {l : Filter α} {b : α} (hg : Tendsto g cofinite l) (hb : pure b ≤ l) :
    ∃ x : ℕ → α, Tendsto x atTop l ∧ range g ⊆ range x := by
  have h_tendsto_extend (f : ι → ℕ) : Tendsto (Function.extend f g fun x => b) atTop l := by
    rw [← Nat.cofinite_eq_atTop]
    exact Paclib.Filter.Tendsto.extend_cofinite hg f hb
  have h_range_subset (f : ι → ℕ) (hf : Function.Injective f) : range g ⊆ range (Function.extend f g fun x => b) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, hf.extend_apply _ _ _⟩
  have h_of_injective (f : ι → ℕ) (hf : Function.Injective f) : ∃ x : ℕ → α, Tendsto x atTop l ∧ range g ⊆ range x := by
    refine ⟨Function.extend f g fun _ => b, ?_, ?_⟩
    · exact h_tendsto_extend f
    · exact h_range_subset f hf
  show ∃ x : ℕ → α, Tendsto x atTop l ∧ range g ⊆ range x
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  exact h_of_injective f hf

end Paclib
