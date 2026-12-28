/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finset.Powerset`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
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
  have h_sdiff (w : Finset α) (hw : w ∈ powersetCard k (s \ t)) : (w ∪ t) \ t = w :=
    union_sdiff_cancel_right (disjoint_sdiff_self_left.mono_left (mem_powersetCard.1 hw).1)
  have h_injOn : Set.InjOn (· ∪ t) (powersetCard k (s \ t) : Set (Finset α)) := fun u hu v hv huv =>
    (h_sdiff u hu).symm.trans ((congrArg (· \ t) huv).trans (h_sdiff v hv))
  show #{u ∈ powersetCard (#t + k) s | t ⊆ u} = (#s - #t).choose k
  rw [Finset.filter_subset_powersetCard_card_add h, card_image_of_injOn h_injOn, card_powersetCard, card_sdiff_of_subset h]

open _root_.Finset in
/-- How many subsets of size `n` meet `t` in `k` elements.
(Tau Ceti: `Finset.card_filter_powersetCard_card_inter`) -/
theorem Finset.card_filter_card_inter_eq_powersetCard {α : Type*} [DecidableEq α] (s t : Finset α) {n k : ℕ} (hkn : k ≤ n) :
    #((s.powersetCard n).filter fun u => #(u ∩ t) = k) =
      (#(s ∩ t)).choose k * (#(s \ t)).choose (n - k) := by
  have h_mem_filter (u : Finset α) : u ∈ {u ∈ s.powersetCard n | #(u ∩ t) = k} ↔ (u ⊆ s ∧ #u = n) ∧ #(u ∩ t) = k := by
    rw [mem_filter, mem_powersetCard]
  have h_mem_product (p : Finset α × Finset α) : p ∈ (s ∩ t).powersetCard k ×ˢ (s \ t).powersetCard (n - k) ↔
      (p.1 ⊆ s ∩ t ∧ #p.1 = k) ∧ p.2 ⊆ s \ t ∧ #p.2 = n - k := by
    rw [mem_product, mem_powersetCard, mem_powersetCard]
  have h_card_sdiff {u : Finset α} (hun : #u = n) (hut : #(u ∩ t) = k) : #(u \ t) = n - k := by
    rw [← hun, ← hut, ← card_sdiff_add_card_inter u t, Nat.add_sub_cancel]
  have h_subset {a : Finset α} (ha : a ⊆ s ∩ t) : a ⊆ t := ha.trans inter_subset_right
  have h_disjoint {b : Finset α} (hb : b ⊆ s \ t) : Disjoint b t := disjoint_of_subset_left hb sdiff_disjoint
  have h_union_inter {a b : Finset α} (ha : a ⊆ s ∩ t) (hb : b ⊆ s \ t) : (a ∪ b) ∩ t = a := by
    rw [union_inter_distrib_right, inter_eq_left.2 (h_subset ha), disjoint_iff_inter_eq_empty.1 (h_disjoint hb), union_empty]
  have h_union_sdiff {a b : Finset α} (ha : a ⊆ s ∩ t) (hb : b ⊆ s \ t) : (a ∪ b) \ t = b := by
    rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 (h_subset ha), sdiff_eq_self_of_disjoint (h_disjoint hb), empty_union]
  have h_card_union {a b : Finset α} (ha : a ⊆ s ∩ t) (hb : b ⊆ s \ t) (hak : #a = k) (hbn : #b = n - k) : #(a ∪ b) = n := by
    rw [card_union_of_disjoint ((h_disjoint hb).symm.mono_left (h_subset ha)), hak, hbn, Nat.add_sub_of_le hkn]
  have h_mapsTo {u : Finset α} (hu : (u ⊆ s ∧ #u = n) ∧ #(u ∩ t) = k) :
      (u ∩ t, u \ t) ∈ (s ∩ t).powersetCard k ×ˢ (s \ t).powersetCard (n - k) :=
    (h_mem_product _).2 ⟨⟨inter_subset_inter hu.1.1 Subset.rfl, hu.2⟩, sdiff_subset_sdiff hu.1.1 Subset.rfl, h_card_sdiff hu.1.2 hu.2⟩
  have h_mapsTo_union {p : Finset α × Finset α} (hp : (p.1 ⊆ s ∩ t ∧ #p.1 = k) ∧ p.2 ⊆ s \ t ∧ #p.2 = n - k) :
      p.1 ∪ p.2 ∈ {u ∈ s.powersetCard n | #(u ∩ t) = k} :=
    (h_mem_filter _).2 ⟨⟨union_subset (hp.1.1.trans inter_subset_left) (hp.2.1.trans sdiff_subset),
      h_card_union hp.1.1 hp.2.1 hp.1.2 hp.2.2⟩, (h_union_inter hp.1.1 hp.2.1).symm ▸ hp.1.2⟩
  have h_leftInverse (u : Finset α) : u ∩ t ∪ u \ t = u := by
    rw [union_comm, sdiff_union_inter]
  have h_rightInverse {p : Finset α × Finset α} (hp : (p.1 ⊆ s ∩ t ∧ #p.1 = k) ∧ p.2 ⊆ s \ t ∧ #p.2 = n - k) :
      ((p.1 ∪ p.2) ∩ t, (p.1 ∪ p.2) \ t) = p :=
    Prod.ext (h_union_inter hp.1.1 hp.2.1) (h_union_sdiff hp.1.1 hp.2.1)
  show #((s.powersetCard n).filter fun u => #(u ∩ t) = k) = (#(s ∩ t)).choose k * (#(s \ t)).choose (n - k)
  rw [card_nbij' (fun u => (u ∩ t, u \ t)) (fun p => p.1 ∪ p.2) (fun u hu => h_mapsTo ((h_mem_filter u).1 hu))
    (fun p hp => h_mapsTo_union ((h_mem_product p).1 hp)) (fun u _ => h_leftInverse u)
    (fun p hp => h_rightInverse ((h_mem_product p).1 hp)), card_product, card_powersetCard, card_powersetCard]

end Paclib
