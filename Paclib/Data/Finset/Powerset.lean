/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finset.Powerset`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset in
/-- (formal-conjectures: `filter_subset_powersetCard_card_add_one`, there for `k = 1`) -/
theorem Finset.filter_subset_powersetCard_card_add {α : Type*} [DecidableEq α] {s t : Finset α} (h : t ⊆ s) (k : ℕ) :
    {u ∈ powersetCard (#t + k) s | t ⊆ u} = (powersetCard k (s \ t)).image (· ∪ t) := by
  ext u
  simp only [mem_filter, mem_powersetCard, mem_image]
  exact ⟨fun ⟨⟨hus, hu⟩, htu⟩ => ⟨u \ t, ⟨sdiff_subset_sdiff hus le_rfl, by rw [card_sdiff_of_subset htu, hu, Nat.add_sub_cancel_left]⟩,
      sdiff_union_of_subset htu⟩,
    fun ⟨v, ⟨hvs, hv⟩, h_eq⟩ => h_eq ▸ ⟨⟨union_subset (hvs.trans sdiff_subset) h, by
      rw [card_union_of_disjoint (disjoint_sdiff_self_left.mono_left hvs), hv, add_comm]⟩, subset_union_right⟩⟩

open _root_.Finset in
/-- (formal-conjectures: `card_filter_subset_powersetCard_card_add_one`, there for `k = 1`) -/
theorem Finset.card_filter_subset_powersetCard_card_add {α : Type*} [DecidableEq α] {s t : Finset α} (h : t ⊆ s) (k : ℕ) :
    #{u ∈ powersetCard (#t + k) s | t ⊆ u} = (#s - #t).choose k := by
  have h_injOn : Set.InjOn (· ∪ t) (powersetCard k (s \ t) : Set (Finset α)) := fun u hu v hv huv => by
    have h_sdiff (w : Finset α) (hw : w ∈ powersetCard k (s \ t)) : (w ∪ t) \ t = w :=
      union_sdiff_cancel_right (disjoint_sdiff_self_left.mono_left (mem_powersetCard.1 hw).1)
    exact (h_sdiff u hu).symm.trans ((congrArg (· \ t) huv).trans (h_sdiff v hv))
  show #{u ∈ powersetCard (#t + k) s | t ⊆ u} = (#s - #t).choose k
  rw [Finset.filter_subset_powersetCard_card_add h, card_image_of_injOn h_injOn, card_powersetCard, card_sdiff_of_subset h]

end Paclib
