/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.
-/
import Mathlib.GroupTheory.Index
import Paclib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.GroupTheory.Index`.

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.

## From CFSG

The lemmas marked "CFSG" are adapted from AxiomMath's formalization of the classification of finite simple groups, which is under the
Apache 2.0 licence, as paclib is. `docs/cfsg.md` says how they were chosen.
-/

namespace Paclib

open _root_.Equiv _root_.MulAction
variable {A X : Type*} [Group A] [MulAction A X]

/-- The index of a stabilizer is at most the number of possible images. (crypto-notes:
`PermGroups.relIndex_stabilizer_le`) -/
theorem relIndex_stabilizer_le_card {G : Subgroup A} {Γ : Finset X} {p : X} (b : A) (h : ∀ g ∈ G, (b * g) • p ∈ Γ) :
    (stabilizer A p).relIndex G ≤ Γ.card := by
  have h_mk_mul_smul_injective (rep : G ⧸ (stabilizer A p).subgroupOf G → G) (spec : ∀ c, QuotientGroup.mk (rep c) = c) :
      Function.Injective fun c => (⟨_, h _ (rep c).2⟩ : {q // q ∈ Γ}) := by
    intro c d eq
    rw [← spec c, ← spec d]
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (inv_mul_mem_stabilizer_iff.2
      (MulAction.injective b (by simpa only [mul_smul] using congrArg Subtype.val eq.symm))))
  show (stabilizer A p).relIndex G ≤ Γ.card
  choose rep spec using QuotientGroup.mk_surjective (s := (stabilizer A p).subgroupOf G)
  exact (Nat.card_le_card_of_injective _ (h_mk_mul_smul_injective rep spec)).trans (Nat.card_eq_finsetCard Γ).le

open _root_.Subgroup in
/-- The index of `H ∩ K` in `K` is at most the index of `H`, if that is finite. (abc-lean:
`Subgroup.relIndex_le_index`) -/
theorem Subgroup.relIndex_le_index {G : Type*} [Group G] {H K : Subgroup G} [H.FiniteIndex] :
    H.relIndex K ≤ H.index :=
  (relIndex_le_of_le_right le_top (by simpa using index_ne_zero)).trans_eq (relIndex_top_right H)

section
variable {G : Type*} [Group G]

open scoped _root_.Pointwise in
/-- `H` has the same index in `H ⊔ K` as in `K`, if every element of `H ⊔ K` is a product of one of `K` and one of `H`. -/
theorem Subgroup.relIndex_sup_of_coe_sup_eq_mul {H K : Subgroup G} (h : ((H ⊔ K : Subgroup G) : Set G) = (K : Set G) * H) :
    H.relIndex (H ⊔ K) = H.relIndex K := by
  have h_mk (x : (H ⊔ K : Subgroup G)) (k : G) (hk : k ∈ K) (a : G) (ha : a ∈ H) (hx : k * a = x) :
      Subgroup.quotientSubgroupOfEmbeddingOfLE H (le_sup_right : K ≤ H ⊔ K) (QuotientGroup.mk ⟨k, hk⟩) = QuotientGroup.mk x := by
    rw [_root_.Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk, QuotientGroup.eq, _root_.Subgroup.mem_subgroupOf]
    simpa [← hx] using ha
  have h_exists (x : (H ⊔ K : Subgroup G)) : ∃ k ∈ (K : Set G), ∃ a ∈ (H : Set G), k * a = x := Set.mem_mul.1 (h ▸ x.2)
  have h_surjective : Function.Surjective (Subgroup.quotientSubgroupOfEmbeddingOfLE H (le_sup_right : K ≤ H ⊔ K)) := by
    rintro ⟨x⟩
    obtain ⟨k, hk, a, ha, hx⟩ := h_exists x
    exact ⟨_, h_mk x k hk a ha hx⟩
  show H.relIndex (H ⊔ K) = H.relIndex K
  exact (Nat.card_eq_of_bijective _ ⟨Function.Embedding.injective _, h_surjective⟩).symm

/-- Mathlib's `Subgroup.relIndex_sup_right` is the case of a normal subgroup `H`. -/
theorem Subgroup.relIndex_sup_of_le_normalizer {H K : Subgroup G} (h : K ≤ Subgroup.normalizer (H : Set G)) :
    H.relIndex (H ⊔ K) = H.relIndex K :=
  Subgroup.relIndex_sup_of_coe_sup_eq_mul (by rw [sup_comm, _root_.Subgroup.coe_mul_of_left_le_normalizer_right K H h])

/-- The same if it is `H` that normalizes `K`. -/
theorem Subgroup.relIndex_sup_of_le_normalizer' {H K : Subgroup G} (h : H ≤ Subgroup.normalizer (K : Set G)) :
    H.relIndex (H ⊔ K) = H.relIndex K :=
  Subgroup.relIndex_sup_of_coe_sup_eq_mul (by rw [sup_comm, _root_.Subgroup.coe_mul_of_right_le_normalizer_left K H h])

/-- (CFSG: `GroupTheory.WielandtProduct.index_dvd_card_of_sup_eq_top`, for a finite group) -/
theorem Subgroup.index_dvd_card_of_sup_eq_top {H K : Subgroup G} [K.Normal] (h : H ⊔ K = ⊤) : H.index ∣ Nat.card K := by
  have h_index : H.index = H.relIndex K := by
    rw [← Subgroup.relIndex_sup_of_le_normalizer' _root_.Subgroup.le_normalizer_of_normal, h, _root_.Subgroup.relIndex_top_right]
  show H.index ∣ Nat.card K
  exact h_index ▸ _root_.Subgroup.relIndex_dvd_card H K

/-- A subgroup whose order is prime to the index of a normal subgroup `K` lies in `K`. (CFSG:
`GroupTheory.WielandtProduct.le_of_coprime_index`, for a finite group) -/
theorem Subgroup.le_of_coprime_card_index {K H : Subgroup G} [K.Normal] (h : (Nat.card H).Coprime K.index) : H ≤ K := by
  have h_dvd_card : Nat.card (H.map (QuotientGroup.mk' K)) ∣ Nat.card H := _root_.Subgroup.card_map_dvd _ _
  have h_dvd_index : Nat.card (H.map (QuotientGroup.mk' K)) ∣ K.index := _root_.Subgroup.card_subgroup_dvd_card _
  have h_card : Nat.card (H.map (QuotientGroup.mk' K)) = 1 := Nat.eq_one_of_dvd_coprimes h h_dvd_card h_dvd_index
  show H ≤ K
  rwa [_root_.Subgroup.card_eq_one, _root_.Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h_card

/-- If `C` normalizes `K`, then a subgroup of `K ⊔ C` whose order is prime to that of `C` lies in `K`. (CFSG:
`GroupTheory.le_of_le_sup_of_isPGroup_of_not_dvd_card`, for a `p`-subgroup of a finite group) -/
theorem Subgroup.le_of_le_sup_of_coprime {K C Q : Subgroup G} (hC : C ≤ Subgroup.normalizer (K : Set G)) (hQ : Q ≤ K ⊔ C)
    (h : (Nat.card Q).Coprime (Nat.card C)) : Q ≤ K := by
  have h_normal : (K.subgroupOf (K ⊔ C)).Normal :=
    _root_.Subgroup.normal_subgroupOf_of_le_normalizer (sup_le _root_.Subgroup.le_normalizer hC)
  have h_index : (K.subgroupOf (K ⊔ C)).index = K.relIndex C := Subgroup.relIndex_sup_of_le_normalizer hC
  have h_card : Nat.card (Q.subgroupOf (K ⊔ C)) = Nat.card Q := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ).toEquiv
  have h_coprime : (Nat.card (Q.subgroupOf (K ⊔ C))).Coprime (K.subgroupOf (K ⊔ C)).index := by
    rw [h_index, h_card]
    exact h.coprime_dvd_right (_root_.Subgroup.relIndex_dvd_card K C)
  have h_le : Q.subgroupOf (K ⊔ C) ≤ K.subgroupOf (K ⊔ C) := Subgroup.le_of_coprime_card_index h_coprime
  show Q ≤ K
  exact fun x hx => h_le (x := ⟨x, hQ hx⟩) hx

end

end Paclib
