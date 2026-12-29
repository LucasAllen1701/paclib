/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.
-/
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Paclib.Algebra.Group.Subgroup.Pointwise
import Paclib.GroupTheory.Sylow
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.Nilpotent`

## From CFSG

The lemmas marked "CFSG" are adapted from AxiomMath's formalization of the classification of finite simple groups, which is under the
Apache 2.0 licence, as paclib is. `docs/cfsg.md` says how they were chosen.
-/

namespace Paclib

variable {G N : Type*} [Group G] [Group N]

open scoped commutatorElement in
/-- In a nilpotent group, `A ≤ ⁅A, ⊤⁆` only for the trivial subgroup. -/
theorem Subgroup.eq_bot_of_le_commutator_top [Group.IsNilpotent G] {A : Subgroup G} (h : A ≤ ⁅A, (⊤ : Subgroup G)⁆) : A = ⊥ := by
  have h_zero : A ≤ (⊤ : Subgroup G).lowerCentralSeries 0 := by simp
  have h_succ (n : ℕ) (ih : A ≤ (⊤ : Subgroup G).lowerCentralSeries n) : A ≤ (⊤ : Subgroup G).lowerCentralSeries (n + 1) :=
    h.trans (_root_.Subgroup.commutator_mono ih le_rfl)
  have h_le (n : ℕ) : A ≤ (⊤ : Subgroup G).lowerCentralSeries n := by
    induction n with
    | zero => exact h_zero
    | succ n ih => exact h_succ n ih
  show A = ⊥
  obtain ⟨n, hn⟩ := _root_.Subgroup.nilpotent_iff_lowerCentralSeries.1 ‹Group.IsNilpotent G›
  exact le_bot_iff.1 (hn ▸ h_le n)

open scoped commutatorElement in
/-- A form of Nakayama's lemma for nilpotent groups. (CFSG: `GroupTheory.HuppertProduct.le_of_le_sup_commutator_top`) -/
theorem Subgroup.le_of_le_sup_commutator_top [Group.IsNilpotent G] {K A : Subgroup G} [K.Normal]
    (h : A ≤ K ⊔ ⁅A, (⊤ : Subgroup G)⁆) : A ≤ K := by
  have h_map_le : A.map (QuotientGroup.mk' K) ≤ ⁅A.map (QuotientGroup.mk' K), (⊤ : Subgroup (G ⧸ K))⁆ := by
    rw [← _root_.Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective K), ← _root_.Subgroup.map_commutator,
      _root_.Subgroup.map_le_map_iff, QuotientGroup.ker_mk', sup_comm]
    exact h
  have h_eq_bot : A.map (QuotientGroup.mk' K) = ⊥ := Subgroup.eq_bot_of_le_commutator_top h_map_le
  show A ≤ K
  rwa [_root_.Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h_eq_bot

open scoped commutatorElement in
/-- The same for a nilpotent subgroup `H` that normalizes `K`. (CFSG: `GroupTheory.HuppertProduct.le_of_le_sup_commutator`, for `K ≤ H`) -/
theorem Subgroup.le_of_le_sup_commutator {H K L : Subgroup G} [Group.IsNilpotent H] (hK : H ≤ Subgroup.normalizer (K : Set G))
    (hL : L ≤ H) (h : L ≤ K ⊔ ⁅L, H⁆) : L ≤ K := by
  have h_normal : (K.subgroupOf H).Normal := _root_.Subgroup.normal_subgroupOf_of_le_normalizer hK
  have h_commutator_le : ⁅L, H⁆ ≤ H := (_root_.Subgroup.commutator_mono hL le_rfl).trans (_root_.Subgroup.commutator_le_self H)
  have h_le_inf_sup : L ≤ K ⊓ H ⊔ ⁅L, H⁆ := by
    rw [← Subgroup.sup_inf_of_le_normalizer (h_commutator_le.trans hK) h_commutator_le]
    exact le_inf h hL
  have h_le_sup : L.subgroupOf H ≤ K.subgroupOf H ⊔ ⁅L.subgroupOf H, (⊤ : Subgroup H)⁆ := by
    rw [← _root_.Subgroup.map_subtype_le_map_subtype, _root_.Subgroup.map_sup, _root_.Subgroup.map_commutator,
      _root_.Subgroup.map_subgroupOf_eq_of_le hL, _root_.Subgroup.subgroupOf_map_subtype, ← MonoidHom.range_eq_map,
      _root_.Subgroup.range_subtype]
    exact h_le_inf_sup
  have h_le : L.subgroupOf H ≤ K.subgroupOf H := Subgroup.le_of_le_sup_commutator_top h_le_sup
  show L ≤ K
  exact fun x hx => h_le (x := ⟨x, hL hx⟩) hx

/-- If elements generate a finite nilpotent group, then it is a `p`-group exactly when their orders are powers of `p`. (CFSG:
`GroupTheory.isPGroup_closure_of_isNilpotent`, one direction, in a finite nilpotent group) -/
theorem IsPGroup.closure_iff_of_isNilpotent {p : ℕ} [Fact p.Prime] {S : Set G} [Finite (Subgroup.closure S)]
    [Group.IsNilpotent (Subgroup.closure S)] : IsPGroup p (Subgroup.closure S) ↔ ∀ s ∈ S, ∃ k : ℕ, s ^ p ^ k = 1 := by
  have h_exists (h : IsPGroup p (Subgroup.closure S)) (s : G) (hs : s ∈ S) : ∃ k : ℕ, s ^ p ^ k = 1 := by
    simpa [Subtype.ext_iff] using h ⟨s, _root_.Subgroup.subset_closure hs⟩
  have h_exists_coe (h : ∀ s ∈ S, ∃ k : ℕ, s ^ p ^ k = 1) :
      ∀ s ∈ ((↑) ⁻¹' S : Set (Subgroup.closure S)), ∃ k : ℕ, s ^ p ^ k = 1 := by
    simpa [Subtype.ext_iff] using fun s _ hs => h s hs
  have h_top (h : ∀ s ∈ S, ∃ k : ℕ, s ^ p ^ k = 1) : IsPGroup p (⊤ : Subgroup (Subgroup.closure S)) := by
    rw [← _root_.Subgroup.closure_closure_coe_preimage, Sylow.isPGroup_closure_iff default]
    exact h_exists_coe h
  have h_isPGroup (h : ∀ s ∈ S, ∃ k : ℕ, s ^ p ^ k = 1) : IsPGroup p (Subgroup.closure S) :=
    (h_top h).of_equiv _root_.Subgroup.topEquiv
  show IsPGroup p (Subgroup.closure S) ↔ ∀ s ∈ S, ∃ k : ℕ, s ^ p ^ k = 1
  exact ⟨h_exists, h_isPGroup⟩

/-- If the kernel of `f` is central, then elements whose orders are powers of `p` generate a `p`-group as soon as their images do. (CFSG:
`GroupTheory.isPGroup_closure_of_map_center`, for the quotient by the center of a finite group) -/
theorem IsPGroup.closure_of_map_of_ker_le_center {p : ℕ} [Fact p.Prime] {S : Set G} [Finite (Subgroup.closure S)] {f : G →* N}
    (hf : f.ker ≤ Subgroup.center G) (hS : ∀ s ∈ S, ∃ k : ℕ, s ^ p ^ k = 1) (h : IsPGroup p ((Subgroup.closure S).map f)) :
    IsPGroup p (Subgroup.closure S) := by
  have h_finite : Finite ((Subgroup.closure S).map f) := .of_surjective _ (f.subgroupMap_surjective _)
  have h_nilpotent_map : Group.IsNilpotent ((Subgroup.closure S).map f) := h.isNilpotent
  have h_ker_le : (f.subgroupMap (Subgroup.closure S)).ker ≤ Subgroup.center (Subgroup.closure S) := by
    intro x hx
    refine _root_.Subgroup.mem_center_iff.2 fun y => Subtype.ext (_root_.Subgroup.mem_center_iff.1 (hf ?_) y)
    exact congrArg Subtype.val hx
  have h_isNilpotent : Group.IsNilpotent (Subgroup.closure S) :=
    _root_.Subgroup.isNilpotent_of_ker_le_center (f.subgroupMap (Subgroup.closure S)) h_ker_le
  show IsPGroup p (Subgroup.closure S)
  exact IsPGroup.closure_iff_of_isNilpotent.2 hS

/-- A finite nontrivial normal subgroup of a `p`-group contains a central element of order `p`. (CFSG:
`GroupTheory.WielandtProduct.exists_orderOf_eq_commute_of_isPGroup`, for the whole group, and `exists_mem_commute_of_le_of_isPGroup`, for
an element other than 1) -/
theorem IsPGroup.exists_mem_orderOf_eq_mem_center {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) {K : Subgroup G} [Finite K] [K.Normal]
    (hK : K ≠ ⊥) : ∃ z ∈ K, orderOf z = p ∧ z ∈ Subgroup.center G := by
  have h_dvd_card : p ∣ Nat.card K := (hG.to_subgroup K).card_eq_or_dvd.resolve_left (mt _root_.Subgroup.card_eq_one.1 hK)
  have h_mem_center (z : K) (hz : z ∈ MulAction.fixedPoints (ConjAct G) K) : (z : G) ∈ Subgroup.center G :=
    _root_.Subgroup.mem_center_iff.2 fun g => mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val (hz (ConjAct.toConjAct g)))
  have h_exists : ∃ z : K, z ∈ MulAction.fixedPoints (ConjAct G) K ∧ 1 ≠ z :=
    (hG.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point K h_dvd_card fun g => smul_one g
  have h_ne_bot : K ⊓ Subgroup.center G ≠ ⊥ := by
    obtain ⟨z, hz, h_ne⟩ := h_exists
    exact fun h => h_ne (Subtype.ext (_root_.Subgroup.mem_bot.1 (h ▸ ⟨z.2, h_mem_center z hz⟩)).symm)
  have h_finite : Finite (K ⊓ Subgroup.center G : Subgroup G) := .of_injective _ (Subgroup.inclusion_injective inf_le_left)
  have h_dvd : p ∣ Nat.card (K ⊓ Subgroup.center G : Subgroup G) :=
    (hG.to_subgroup _).card_eq_or_dvd.resolve_left (mt _root_.Subgroup.card_eq_one.1 h_ne_bot)
  show ∃ z ∈ K, orderOf z = p ∧ z ∈ Subgroup.center G
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p h_dvd
  exact ⟨z, z.2.1, (_root_.Subgroup.orderOf_coe z).trans hz, z.2.2⟩

end Paclib
