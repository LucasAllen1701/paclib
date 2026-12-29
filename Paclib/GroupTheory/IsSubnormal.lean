/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.
-/
import Mathlib.GroupTheory.IsSubnormal
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Order.CompactlyGenerated.Basic
import Paclib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.IsSubnormal`

## From CFSG

The lemmas marked "CFSG" are adapted from AxiomMath's formalization of the classification of finite simple groups, which is under the
Apache 2.0 licence, as paclib is. `docs/cfsg.md` says how they were chosen.
-/

namespace Paclib

universe u
variable {G : Type*} [Group G]

/-- (CFSG: a step of `GroupTheory.isSubnormal_sup_of_card`) -/
theorem Subgroup.isSubnormal_sup_of_normal {A B : Subgroup G} [A.Normal] (hB : B.IsSubnormal) : (A ⊔ B).IsSubnormal := by
  have h_comap : ((B.map (QuotientGroup.mk' A)).comap (QuotientGroup.mk' A)).IsSubnormal :=
    (hB.map (QuotientGroup.mk'_surjective A)).comap _
  show (A ⊔ B).IsSubnormal
  rwa [_root_.Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm] at h_comap

/-- If `B` is subnormal in `H`, and a normal subgroup `K` with `K ⊔ H = ⊤` normalizes `B`, then `B` is subnormal in the whole group.
(CFSG: `GroupTheory.isSubnormal_of_sup_eq_top`) -/
theorem Subgroup.isSubnormal_of_sup_eq_top {B H K : Subgroup G} [K.Normal] (hBH : B ≤ H) (hB : (B.subgroupOf H).IsSubnormal)
    (hK : K ≤ Subgroup.normalizer (B : Set G)) (h : K ⊔ H = ⊤) : B.IsSubnormal := by
  have h_surjective : Function.Surjective ((QuotientGroup.mk' K).comp H.subtype) := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, _root_.Subgroup.range_subtype,
      ← _root_.Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective K), ← h, _root_.Subgroup.map_sup,
      (_root_.Subgroup.map_eq_bot_iff K).2 (QuotientGroup.ker_mk' K).ge, bot_sup_eq]
  have h_map : (B.map (QuotientGroup.mk' K)).IsSubnormal := by
    rw [← _root_.Subgroup.map_subgroupOf_eq_of_le hBH, _root_.Subgroup.map_map]
    exact hB.map h_surjective
  have h_sup : (B ⊔ K).IsSubnormal := by
    rw [← QuotientGroup.ker_mk' K, ← _root_.Subgroup.comap_map_eq]
    exact h_map.comap _
  have h_normal : (B.subgroupOf (B ⊔ K)).Normal :=
    _root_.Subgroup.normal_subgroupOf_of_le_normalizer (sup_le _root_.Subgroup.le_normalizer hK)
  show B.IsSubnormal
  exact .trans le_sup_left h_normal.isSubnormal h_sup

/-- If two subnormal subgroups of `K` always generate a subnormal one, and `K` is subnormal, then the same goes for subnormal subgroups
that lie in `K`. (CFSG: a step of `GroupTheory.isSubnormal_sup_of_card`) -/
theorem Subgroup.isSubnormal_sup_of_le {K : Subgroup G} (hK : K.IsSubnormal)
    (h : ∀ A B : Subgroup K, A.IsSubnormal → B.IsSubnormal → (A ⊔ B).IsSubnormal) {A B : Subgroup G}
    (hAK : A ≤ K) (hBK : B ≤ K) (hA : A.IsSubnormal) (hB : B.IsSubnormal) : (A ⊔ B).IsSubnormal := by
  have h_map_sup : (A.subgroupOf K ⊔ B.subgroupOf K).map K.subtype = A ⊔ B := by
    rw [_root_.Subgroup.map_sup, _root_.Subgroup.map_subgroupOf_eq_of_le hAK, _root_.Subgroup.map_subgroupOf_eq_of_le hBK]
  show (A ⊔ B).IsSubnormal
  exact h_map_sup ▸ .trans' (h _ _ hA.subgroupOf hB.subgroupOf) hK

/-- If `A` is normal in a subnormal subgroup `M`, and `B ≤ M` is subnormal, then `A ⊔ B` is subnormal. -/
theorem Subgroup.IsSubnormal.sup_of_le_of_le_normalizer {A B M : Subgroup G} (hM : M.IsSubnormal) (hB : B.IsSubnormal) (hAM : A ≤ M)
    (hBM : B ≤ M) (hMA : M ≤ Subgroup.normalizer (A : Set G)) : (A ⊔ B).IsSubnormal := by
  have h_normal : (A.subgroupOf M).Normal := _root_.Subgroup.normal_subgroupOf_of_le_normalizer hMA
  have h_subgroupOf : ((A ⊔ B).subgroupOf M).IsSubnormal := by
    rw [_root_.Subgroup.subgroupOf_sup hAM hBM]
    exact Subgroup.isSubnormal_sup_of_normal hB.subgroupOf
  show (A ⊔ B).IsSubnormal
  exact .trans (sup_le hAM hBM) h_subgroupOf hM

/-- Two subnormal subgroups generate a subnormal one if one of them normalizes the other. -/
theorem Subgroup.IsSubnormal.sup_of_le_normalizer {A B : Subgroup G} (hA : A.IsSubnormal) (hB : B.IsSubnormal)
    (h : B ≤ Subgroup.normalizer (A : Set G)) : (A ⊔ B).IsSubnormal := by
  -- The largest subgroup of `K` that `B` normalizes. A chain from `A` to `⊤` stays one if each `K` in it is replaced by `core K`.
  let core (K : Subgroup G) : Subgroup G := ⨅ b : B, K.comap (MulAut.conj (b : G)).toMonoidHom
  have h_mem_core (K : Subgroup G) (x : G) : x ∈ core K ↔ ∀ b ∈ B, b * x * b⁻¹ ∈ K := by simp [core, _root_.Subgroup.mem_iInf]
  have h_core_eq : core A = A := by
    ext x
    rw [h_mem_core]
    exact ⟨fun hx => by simpa using hx 1 (one_mem B), fun hx b hb => (_root_.Subgroup.mem_normalizer_iff.1 (h hb) x).1 hx⟩
  have h_core_mono (K L : Subgroup G) (hKL : K ≤ L) : core K ≤ core L := fun x hx =>
    (h_mem_core L x).2 fun b hb => hKL ((h_mem_core K x).1 hx b hb)
  have h_le_normalizer (K : Subgroup G) : B ≤ Subgroup.normalizer (core K : Set G) :=
    _root_.Subgroup.le_normalizer_iff.2 fun b hb x hx => (h_mem_core K _).2 fun c hc => by
      simpa [mul_assoc] using (h_mem_core K x).1 hx (c * b) (mul_mem hc hb)
  have h_core_le_normalizer (K L : Subgroup G) (hLK : L ≤ Subgroup.normalizer (K : Set G)) :
      core L ≤ Subgroup.normalizer (core K : Set G) :=
    _root_.Subgroup.le_normalizer_iff.2 fun y hy x hx => (h_mem_core K _).2 fun b hb => by
      simpa [mul_assoc] using (_root_.Subgroup.mem_normalizer_iff.1 (hLK ((h_mem_core L y).1 hy b hb)) _).1 ((h_mem_core K x).1 hx b hb)
  have h_top : (core ⊤ ⊔ B).IsSubnormal := by simp [core]
  have h_step (K L : Subgroup G) (hKL : K ≤ L) (hN : (K.subgroupOf L).Normal) (ih : (core L ⊔ B).IsSubnormal) :
      (core K ⊔ B).IsSubnormal :=
    Subgroup.IsSubnormal.sup_of_le_of_le_normalizer ih hB ((h_core_mono K L hKL).trans le_sup_left) le_sup_right
      (sup_le (h_core_le_normalizer K L (_root_.Subgroup.le_normalizer_of_normal_subgroupOf hKL)) (h_le_normalizer K))
  have h_core (K : Subgroup G) (hK : K.IsSubnormal) : (core K ⊔ B).IsSubnormal := by
    induction hK with
    | top => exact h_top
    | step K L hKL _ hN ih => exact h_step K L hKL hN ih
  show (A ⊔ B).IsSubnormal
  exact h_core_eq ▸ h_core A hA

/-- Let there be no infinite ascending chain of subnormal subgroups. If each `A i` generates a subnormal subgroup with every subnormal
subgroup of `⨆ i, A i`, then `⨆ i, A i` is subnormal. -/
theorem Subgroup.isSubnormal_iSup_of_forall_sup [WellFoundedGT {H : Subgroup G // H.IsSubnormal}] {ι : Sort*} {A : ι → Subgroup G}
    (h : ∀ i, ∀ C ≤ ⨆ i, A i, C.IsSubnormal → (A i ⊔ C).IsSubnormal) : (⨆ i, A i).IsSubnormal := by
  have h_exists : ∃ C : Subgroup G, Maximal (fun C => C.IsSubnormal ∧ C ≤ ⨆ i, A i) C := by
    obtain ⟨C, hC, h_max⟩ := WellFounded.has_min (wellFounded_gt (α := {H : Subgroup G // H.IsSubnormal}))
      {C | (C : Subgroup G) ≤ ⨆ i, A i} ⟨⟨⊥, .bot⟩, (bot_le : (⊥ : Subgroup G) ≤ _)⟩
    exact ⟨C, ⟨C.2, hC⟩, fun D hD hCD => not_lt_iff_le_imp_ge.1 (h_max ⟨D, hD.1⟩ hD.2) hCD⟩
  have h_le (C : Subgroup G) (hC : Maximal (fun C => C.IsSubnormal ∧ C ≤ ⨆ i, A i) C) (i : ι) : A i ≤ C :=
    le_sup_left.trans (hC.2 ⟨h i C hC.1.2 hC.1.1, sup_le (le_iSup A i) hC.1.2⟩ le_sup_right)
  show (⨆ i, A i).IsSubnormal
  obtain ⟨C, hC⟩ := h_exists
  exact le_antisymm hC.1.2 (iSup_le (h_le C hC)) ▸ hC.1.1

open scoped _root_.Pointwise in
/-- Let there be no infinite ascending chain of subnormal subgroups. If `A` generates a subnormal subgroup with every subnormal subgroup
of `N`, and `B` normalizes `N`, then the conjugates of `A` by the elements of `B` generate a subnormal subgroup. -/
theorem Subgroup.isSubnormal_iSup_conj_smul [WellFoundedGT {H : Subgroup G // H.IsSubnormal}] {A B N : Subgroup G} (hAN : A ≤ N)
    (hBN : B ≤ Subgroup.normalizer (N : Set G)) (h : ∀ C ≤ N, C.IsSubnormal → (A ⊔ C).IsSubnormal) :
    (⨆ b : B, MulAut.conj (b : G) • A).IsSubnormal := by
  have h_smul_eq (b : B) : MulAut.conj (b : G) • N = N := _root_.Subgroup.mem_normalizer_iff_map_conj_eq.1 (hBN b.2)
  have h_iSup_le : ⨆ b : B, MulAut.conj (b : G) • A ≤ N :=
    iSup_le fun b => (_root_.Subgroup.pointwise_smul_le_pointwise_smul_iff.2 hAN).trans_eq (h_smul_eq b)
  have h_inv_smul_le (b : B) (C : Subgroup G) (hC : C ≤ N) : (MulAut.conj (b : G))⁻¹ • C ≤ N := by
    rwa [_root_.Subgroup.pointwise_smul_subset_iff, inv_inv, h_smul_eq]
  have h_sup (b : B) (C : Subgroup G) (hCN : C ≤ N) (hC : C.IsSubnormal) : (MulAut.conj (b : G) • A ⊔ C).IsSubnormal := by
    simpa [_root_.Subgroup.smul_sup] using (h _ (h_inv_smul_le b C hCN) (hC.smul _)).smul (MulAut.conj (b : G))
  show (⨆ b : B, MulAut.conj (b : G) • A).IsSubnormal
  exact Subgroup.isSubnormal_iSup_of_forall_sup fun b C hC => h_sup b C (hC.trans h_iSup_le)

open scoped _root_.Pointwise in
/-- **Wielandt's theorem**: two subnormal subgroups generate a subnormal subgroup, if there is no infinite ascending chain of subnormal
subgroups. (CFSG: `GroupTheory.isSubnormal_sup`, for a finite group) -/
theorem Subgroup.IsSubnormal.sup [WellFoundedGT {H : Subgroup G // H.IsSubnormal}] {A B : Subgroup G} (hA : A.IsSubnormal)
    (hB : B.IsSubnormal) : (A ⊔ B).IsSubnormal := by
  have h_exists : ∃ n, ∃ f : ℕ → Subgroup G, Monotone f ∧ (∀ i, ((f i).subgroupOf (f (i + 1))).Normal) ∧ f 0 = A ∧ f n = ⊤ :=
    _root_.Subgroup.IsSubnormal.isSubnormal_iff.1 hA
  have h_zero (f : ℕ → Subgroup G) (h0 : f 0 = A) : ∀ B ≤ f 0, B.IsSubnormal → (A ⊔ B).IsSubnormal := by
    intro B hB _
    rwa [sup_eq_left.2 (h0 ▸ hB)]
  have h_succ (K L : Subgroup G) (hAK : A ≤ K) (hLK : L ≤ Subgroup.normalizer (K : Set G))
      (ih : ∀ B ≤ K, B.IsSubnormal → (A ⊔ B).IsSubnormal) (B : Subgroup G) (hBL : B ≤ L) (hB : B.IsSubnormal) : (A ⊔ B).IsSubnormal := by
    rw [← Subgroup.iSup_conj_smul_sup]
    exact Subgroup.IsSubnormal.sup_of_le_normalizer (Subgroup.isSubnormal_iSup_conj_smul hAK (hBL.trans hLK) ih) hB
      (Subgroup.le_normalizer_iSup_conj_smul A B)
  have h_step (f : ℕ → Subgroup G) (hf : Monotone f) (hN : ∀ i, ((f i).subgroupOf (f (i + 1))).Normal) (h0 : f 0 = A) (n : ℕ)
      (ih : ∀ B ≤ f n, B.IsSubnormal → (A ⊔ B).IsSubnormal) : ∀ B ≤ f (n + 1), B.IsSubnormal → (A ⊔ B).IsSubnormal :=
    h_succ (f n) (f (n + 1)) (h0 ▸ hf n.zero_le) (_root_.Subgroup.le_normalizer_of_normal_subgroupOf (hf n.le_succ) (hK := hN n)) ih
  have h_chain (f : ℕ → Subgroup G) (hf : Monotone f) (hN : ∀ i, ((f i).subgroupOf (f (i + 1))).Normal) (h0 : f 0 = A) (n : ℕ) :
      ∀ B ≤ f n, B.IsSubnormal → (A ⊔ B).IsSubnormal := by
    induction n with
    | zero => exact h_zero f h0
    | succ n ih => exact h_step f hf hN h0 n ih
  show (A ⊔ B).IsSubnormal
  obtain ⟨n, f, hf, hN, h0, hn⟩ := h_exists
  exact h_chain f hf hN h0 n B (hn ▸ le_top) hB

/-- Any number of subnormal subgroups generate a subnormal subgroup, if there is no infinite ascending chain of subnormal subgroups. (CFSG:
`GroupTheory.subnormal_subgroups_generated_join`, for a finite group) -/
theorem Subgroup.isSubnormal_iSup [WellFoundedGT {H : Subgroup G // H.IsSubnormal}] {ι : Sort*} {A : ι → Subgroup G}
    (hA : ∀ i, (A i).IsSubnormal) : (⨆ i, A i).IsSubnormal :=
  Subgroup.isSubnormal_iSup_of_forall_sup fun i _ _ hC => Subgroup.IsSubnormal.sup (hA i) hC

end Paclib
