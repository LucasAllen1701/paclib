/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/Stacks (commit d759079), Apache 2.0.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.
-/
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Group.Subgroup.Pointwise`

## From Stacks

The lemmas marked "Stacks" are adapted from the `StacksCore` part of AxiomMath's formalization of the Stacks project, which is under the
Apache 2.0 licence, as paclib is. `docs/stacks.md` says how they were chosen.

## From CFSG

The lemmas marked "CFSG" are adapted from AxiomMath's formalization of the classification of finite simple groups, which is under the
Apache 2.0 licence, as paclib is. `docs/cfsg.md` says how they were chosen.
-/

namespace Paclib

open scoped _root_.Pointwise in
/-- A coset `x • H` lies in a subgroup `K` exactly when `x` and `H` do. (Stacks: `Ideal.vadd_coe_subset_iff`, for ideals) -/
@[to_additive /-- A coset `x + H` lies in an additive subgroup `K` exactly when `x` and `H` do. -/]
theorem smul_coe_subset_coe_iff {G S T : Type*} [Group G] [SetLike S G] [OneMemClass S G] [SetLike T G] [SubgroupClass T G]
    {H : S} {K : T} {x : G} : x • (H : Set G) ⊆ K ↔ x ∈ K ∧ (H : Set G) ⊆ K := by
  have h_mem (h : x • (H : Set G) ⊆ K) : x ∈ K := by
    simpa using h (Set.smul_mem_smul_set (one_mem H))
  have h_subset (h : x • (H : Set G) ⊆ K) : (H : Set G) ⊆ K := fun _ hy =>
    (mul_mem_cancel_left (h_mem h)).1 (h (Set.smul_mem_smul_set hy))
  have h_smul_subset (h : x ∈ K ∧ (H : Set G) ⊆ K) : x • (H : Set G) ⊆ K :=
    Set.smul_set_subset_iff.2 fun _ hy => mul_mem h.1 (h.2 hy)
  show x • (H : Set G) ⊆ K ↔ x ∈ K ∧ (H : Set G) ⊆ K
  exact ⟨fun h => ⟨h_mem h, h_subset h⟩, h_smul_subset⟩

section
variable {G : Type*} [Group G]

/-- **Dedekind's modular law** for a subgroup `H ≤ K` that normalizes `P`. (CFSG: `GroupTheory.sup_inf_normalizer_eq`, for the normalizer
of `H` in place of `K`) -/
theorem Subgroup.sup_inf_of_le_normalizer {P H K : Subgroup G} (hHP : H ≤ Subgroup.normalizer (P : Set G)) (hHK : H ≤ K) :
    (P ⊔ H) ⊓ K = P ⊓ K ⊔ H := by
  have h_mem (p : G) (hp : p ∈ P) (h : G) (hh : h ∈ H) (hK : p * h ∈ K) : p * h ∈ P ⊓ K ⊔ H :=
    _root_.Subgroup.mul_mem_sup ⟨hp, (K.mul_mem_cancel_right (hHK hh)).1 hK⟩ hh
  have h_exists (x : G) (hx : x ∈ P ⊔ H) : ∃ p ∈ P, ∃ h ∈ H, p * h = x := by
    rwa [← SetLike.mem_coe, _root_.Subgroup.coe_mul_of_right_le_normalizer_left P H hHP] at hx
  have h_le : (P ⊔ H) ⊓ K ≤ P ⊓ K ⊔ H := by
    rintro x ⟨hx, hxK⟩
    obtain ⟨p, hp, h, hh, rfl⟩ := h_exists x hx
    exact h_mem p hp h hh hxK
  have h_ge : P ⊓ K ⊔ H ≤ (P ⊔ H) ⊓ K := sup_le (inf_le_inf_right K le_sup_left) (le_inf le_sup_right hHK)
  show (P ⊔ H) ⊓ K = P ⊓ K ⊔ H
  exact le_antisymm h_le h_ge

open scoped _root_.Pointwise in
/-- The conjugates of `A` by the elements of `B` generate, together with `B`, the same subgroup as `A` and `B`. (CFSG: a step of
`GroupTheory.isSubnormal_sup_of_card`) -/
theorem Subgroup.iSup_conj_smul_sup (A B : Subgroup G) : (⨆ b : B, MulAut.conj (b : G) • A) ⊔ B = A ⊔ B := by
  have h_smul_le (b : B) : MulAut.conj (b : G) • A ≤ A ⊔ B :=
    (_root_.Subgroup.pointwise_smul_le_pointwise_smul_iff.2 le_sup_left).trans_eq
      (_root_.Subgroup.conj_smul_eq_self_of_mem (_root_.Subgroup.mem_sup_right b.2))
  have h_le_iSup : A ≤ ⨆ b : B, MulAut.conj (b : G) • A := by
    simpa using le_iSup (fun b : B => MulAut.conj (b : G) • A) 1
  show (⨆ b : B, MulAut.conj (b : G) • A) ⊔ B = A ⊔ B
  exact le_antisymm (sup_le (iSup_le h_smul_le) le_sup_right) (sup_le_sup_right h_le_iSup B)

open scoped _root_.Pointwise in
/-- `B` normalizes `A` if conjugation by an element of `B` maps `A` into itself. (CFSG: a step of `GroupTheory.isSubnormal_sup_of_card`) -/
theorem Subgroup.le_normalizer_of_conj_smul_le {A B : Subgroup G} (h : ∀ b ∈ B, MulAut.conj b • A ≤ A) :
    B ≤ Subgroup.normalizer (A : Set G) :=
  _root_.Subgroup.le_normalizer_iff.2 fun b hb a ha => h b hb (_root_.Subgroup.smul_mem_pointwise_smul a _ A ha)

open scoped _root_.Pointwise in
/-- `B` normalizes what the conjugates of `A` by the elements of `B` generate. -/
theorem Subgroup.le_normalizer_iSup_conj_smul (A B : Subgroup G) :
    B ≤ Subgroup.normalizer ((⨆ b : B, MulAut.conj (b : G) • A : Subgroup G) : Set G) := by
  have h_smul_le (b : G) (hb : b ∈ B) : MulAut.conj b • ⨆ c : B, MulAut.conj (c : G) • A ≤ ⨆ c : B, MulAut.conj (c : G) • A := by
    refine _root_.Subgroup.pointwise_smul_subset_iff.2 (iSup_le fun c => _root_.Subgroup.pointwise_smul_subset_iff.1 ?_)
    simpa [smul_smul] using le_iSup (fun c : B => MulAut.conj (c : G) • A) (⟨b, hb⟩ * c)
  show B ≤ Subgroup.normalizer ((⨆ b : B, MulAut.conj (b : G) • A : Subgroup G) : Set G)
  exact Subgroup.le_normalizer_of_conj_smul_le h_smul_le

end

end Paclib
