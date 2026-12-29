/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.
-/
import Mathlib.GroupTheory.IsSubnormal
import Mathlib.Algebra.Group.Subgroup.Finite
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

/-- If two subnormal subgroups of `K` always generate a subnormal one, then so do any number of subnormal subgroups that lie in `K`.
(CFSG: `GroupTheory.isSubnormal_iSup_of_pair`, for `K = ⊤`) -/
theorem Subgroup.isSubnormal_iSup_of_forall_le [Finite G] {K : Subgroup G} (hK : K.IsSubnormal)
    (h : ∀ A B : Subgroup K, A.IsSubnormal → B.IsSubnormal → (A ⊔ B).IsSubnormal) {ι : Sort*} {A : ι → Subgroup G}
    (hAK : ∀ i, A i ≤ K) (hA : ∀ i, (A i).IsSubnormal) : (⨆ i, A i).IsSubnormal := by
  classical
  have h_map_iSup : (⨆ i, (A i).subgroupOf K).map K.subtype = ⨆ i, A i := by
    simp only [_root_.Subgroup.map_iSup, _root_.Subgroup.map_subgroupOf_eq_of_le (hAK _)]
  have h_sup (s : Finset (Subgroup K)) (hs : ∀ B ∈ s, B.IsSubnormal) : (s.sup id).IsSubnormal :=
    Finset.sup_induction .bot (fun A hA B hB => h A B hA hB) hs
  have h_finite : (Set.range fun i => (A i).subgroupOf K).Finite := Set.toFinite _
  have h_mem : ∀ B ∈ h_finite.toFinset, B.IsSubnormal := by
    simp only [Set.Finite.mem_toFinset, Set.forall_mem_range]
    exact fun i => (hA i).subgroupOf
  have h_eq : h_finite.toFinset.sup id = ⨆ i, (A i).subgroupOf K := by
    rw [Finset.sup_id_eq_sSup, Set.Finite.coe_toFinset, sSup_range]
  show (⨆ i, A i).IsSubnormal
  rw [← h_map_iSup, ← h_eq]
  exact .trans' (h_sup _ h_mem) hK

/-- The same for two subgroups. -/
theorem Subgroup.isSubnormal_sup_of_le [Finite G] {K : Subgroup G} (hK : K.IsSubnormal)
    (h : ∀ A B : Subgroup K, A.IsSubnormal → B.IsSubnormal → (A ⊔ B).IsSubnormal) {A B : Subgroup G}
    (hAK : A ≤ K) (hBK : B ≤ K) (hA : A.IsSubnormal) (hB : B.IsSubnormal) : (A ⊔ B).IsSubnormal := by
  have h_le (i : Bool) : cond i A B ≤ K := by cases i <;> assumption
  have h_isSubnormal (i : Bool) : (cond i A B).IsSubnormal := by cases i <;> assumption
  show (A ⊔ B).IsSubnormal
  rw [sup_eq_iSup]
  exact Subgroup.isSubnormal_iSup_of_forall_le hK h h_le h_isSubnormal

open scoped _root_.Pointwise in
/-- The induction step of `Paclib.Subgroup.IsSubnormal.sup`: if the theorem holds in every proper subgroup, then it holds in the group.
(CFSG: `GroupTheory.isSubnormal_sup_of_card`) -/
theorem Subgroup.isSubnormal_sup_of_forall_ne_top [Finite G]
    (h : ∀ K : Subgroup G, K ≠ ⊤ → ∀ A B : Subgroup K, A.IsSubnormal → B.IsSubnormal → (A ⊔ B).IsSubnormal)
    {A B : Subgroup G} (hA : A.IsSubnormal) (hB : B.IsSubnormal) : (A ⊔ B).IsSubnormal := by
  -- If `B` and a larger `X` normalize `A`, then either `X ⊔ B = ⊤` and `A` is normal, or the proper subgroup `X ⊔ B` will do.
  have h_normal (A X : Subgroup G) (hXA : X ≤ Subgroup.normalizer (A : Set G)) (hBA : B ≤ Subgroup.normalizer (A : Set G))
      (ht : X ⊔ B = ⊤) : A.Normal :=
    _root_.Subgroup.normalizer_eq_top_iff.1 (top_le_iff.1 (ht.ge.trans (sup_le hXA hBA)))
  have h_of_eq_top (A X : Subgroup G) (hXA : X ≤ Subgroup.normalizer (A : Set G)) (hBA : B ≤ Subgroup.normalizer (A : Set G))
      (ht : X ⊔ B = ⊤) : (A ⊔ B).IsSubnormal :=
    have := h_normal A X hXA hBA ht
    Subgroup.isSubnormal_sup_of_normal hB
  have h_of_ne_top (A X : Subgroup G) (hA : A.IsSubnormal) (hAX : A < X) (hXB : (X ⊔ B).IsSubnormal) (ht : X ⊔ B ≠ ⊤) :
      (A ⊔ B).IsSubnormal :=
    Subgroup.isSubnormal_sup_of_le hXB (h _ ht) (hAX.le.trans le_sup_left) le_sup_right hA hB
  have h_le_normalizer (A X : Subgroup G) (hAX : A < X) (hXA : (A.subgroupOf X).Normal) : X ≤ Subgroup.normalizer (A : Set G) :=
    _root_.Subgroup.le_normalizer_of_normal_subgroupOf hAX.le
  have h_of_lt (A X : Subgroup G) (hA : A.IsSubnormal) (hBA : B ≤ Subgroup.normalizer (A : Set G)) (hAX : A < X)
      (hXA : X ≤ Subgroup.normalizer (A : Set G)) (hXB : (X ⊔ B).IsSubnormal) : (A ⊔ B).IsSubnormal := by
    by_cases ht : X ⊔ B = ⊤
    · exact h_of_eq_top A X hXA hBA ht
    · exact h_of_ne_top A X hA hAX hXB ht
  have h_top_sup : (⊤ ⊔ B).IsSubnormal := by simp
  have h_of_exists (A X : Subgroup G) (ih : ∀ X > A, X.IsSubnormal → (X ⊔ B).IsSubnormal) (hA : A.IsSubnormal)
      (hBA : B ≤ Subgroup.normalizer (A : Set G)) (hAX : A < X) (hX : X.IsSubnormal) (hXA : (A.subgroupOf X).Normal) :
      (A ⊔ B).IsSubnormal :=
    h_of_lt A X hA hBA hAX (h_le_normalizer A X hAX hXA) (ih X hAX hX)
  have h_of_le_normalizer (A : Subgroup G) (ih : ∀ X > A, X.IsSubnormal → (X ⊔ B).IsSubnormal) (hA : A.IsSubnormal)
      (hBA : B ≤ Subgroup.normalizer (A : Set G)) : (A ⊔ B).IsSubnormal := by
    rcases _root_.Subgroup.IsSubnormal.iff_eq_top_or_exists.1 hA with rfl | ⟨X, hAX, hX, hXA⟩
    · exact h_top_sup
    · exact h_of_exists A X ih hA hBA hAX hX hXA
  -- Otherwise the conjugates of `A` by `B` generate a larger subgroup, which lies in a proper normal subgroup.
  have h_smul_le_iSup (A : Subgroup G) (b : B) : MulAut.conj (b : G) • A ≤ ⨆ b : B, MulAut.conj (b : G) • A :=
    le_iSup (fun b : B => MulAut.conj (b : G) • A) b
  have h_le_iSup (A : Subgroup G) : A ≤ ⨆ b : B, MulAut.conj (b : G) • A := by simpa using h_smul_le_iSup A 1
  have h_lt_iSup (A : Subgroup G) (hBA : ¬ B ≤ Subgroup.normalizer (A : Set G)) : A < ⨆ b : B, MulAut.conj (b : G) • A :=
    (h_le_iSup A).lt_of_not_ge fun hle =>
      hBA (Subgroup.le_normalizer_of_conj_smul_le fun b hb => (h_smul_le_iSup A ⟨b, hb⟩).trans hle)
  have h_iSup (A K : Subgroup G) (hA : A.IsSubnormal) (hK : K.Normal) (hAK : A ≤ K) (ht : K < ⊤) :
      (⨆ b : B, MulAut.conj (b : G) • A).IsSubnormal :=
    Subgroup.isSubnormal_iSup_of_forall_le hK.isSubnormal (h K ht.ne)
      (fun b => (_root_.Subgroup.pointwise_smul_le_pointwise_smul_iff.2 hAK).trans_eq (_root_.Subgroup.Normal.conj_smul_eq_self _ K))
      (fun b => hA.smul _)
  have h_ne_top (A : Subgroup G) (hBA : ¬ B ≤ Subgroup.normalizer (A : Set G)) : A ≠ ⊤ := by
    rintro rfl
    exact hBA _root_.Subgroup.le_normalizer_of_normal
  have h_of_not_le (A : Subgroup G) (ih : ∀ X > A, X.IsSubnormal → (X ⊔ B).IsSubnormal) (hA : A.IsSubnormal)
      (hBA : ¬ B ≤ Subgroup.normalizer (A : Set G)) : (A ⊔ B).IsSubnormal := by
    obtain ⟨K, hK, hAK, ht⟩ := hA.exists_normal_and_le_and_lt_top_of_ne (h_ne_top A hBA)
    exact Subgroup.iSup_conj_smul_sup A B ▸ ih _ (h_lt_iSup A hBA) (h_iSup A K hA hK hAK ht)
  have h_step (A : Subgroup G) (ih : ∀ X > A, X.IsSubnormal → (X ⊔ B).IsSubnormal) (hA : A.IsSubnormal) :
      (A ⊔ B).IsSubnormal := by
    by_cases hBA : B ≤ Subgroup.normalizer (A : Set G)
    · exact h_of_le_normalizer A ih hA hBA
    · exact h_of_not_le A ih hA hBA
  show (A ⊔ B).IsSubnormal
  exact WellFoundedGT.induction (motive := fun A => A.IsSubnormal → (A ⊔ B).IsSubnormal) A h_step hA

/-- Two subnormal subgroups of a finite group generate a subnormal subgroup (Wielandt). (CFSG: `GroupTheory.isSubnormal_sup`) -/
theorem Subgroup.IsSubnormal.sup {G : Type u} [Group G] [Finite G] {A B : Subgroup G} (hA : A.IsSubnormal) (hB : B.IsSubnormal) :
    (A ⊔ B).IsSubnormal := by
  have h_step (n : ℕ) (ih : ∀ m < n, ∀ (H : Type u) [Group H] [Finite H], Nat.card H = m →
      ∀ A B : Subgroup H, A.IsSubnormal → B.IsSubnormal → (A ⊔ B).IsSubnormal)
      (H : Type u) [Group H] [Finite H] (hn : Nat.card H = n) (A B : Subgroup H) (hA : A.IsSubnormal) (hB : B.IsSubnormal) :
      (A ⊔ B).IsSubnormal :=
    Subgroup.isSubnormal_sup_of_forall_ne_top (fun K hK => ih _
      (by simpa [hn] using _root_.Subgroup.card_lt_of_lt hK.lt_top) K rfl) hA hB
  have h_card (n : ℕ) : ∀ (H : Type u) [Group H] [Finite H], Nat.card H = n →
      ∀ A B : Subgroup H, A.IsSubnormal → B.IsSubnormal → (A ⊔ B).IsSubnormal := by
    induction n using Nat.strong_induction_on with
    | _ n ih => exact h_step n ih
  show (A ⊔ B).IsSubnormal
  exact h_card _ G rfl A B hA hB

/-- Any number of subnormal subgroups of a finite group generate a subnormal subgroup. (CFSG:
`GroupTheory.subnormal_subgroups_generated_join`) -/
theorem Subgroup.isSubnormal_iSup [Finite G] {ι : Sort*} {A : ι → Subgroup G} (hA : ∀ i, (A i).IsSubnormal) :
    (⨆ i, A i).IsSubnormal :=
  Subgroup.isSubnormal_iSup_of_forall_le .top (fun _ _ => Subgroup.IsSubnormal.sup) (fun _ => le_top) hA

end Paclib
