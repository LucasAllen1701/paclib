/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.
-/
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Paclib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.PGroup`

## From CFSG

The lemmas marked "CFSG" are adapted from AxiomMath's formalization of the classification of finite simple groups, which is under the
Apache 2.0 licence, as paclib is. `docs/cfsg.md` says how they were chosen.
-/

namespace Paclib

variable {G : Type*} [Group G]

open scoped _root_.Pointwise in
/-- If a `p`-group `T` normalizes `L`, then each element of `L ⊔ T` has a `p ^ k`-th power in `L`. (CFSG:
`GroupTheory.exists_pow_prime_pow_mem_of_mem_sup`) -/
theorem IsPGroup.exists_pow_pow_mem {p : ℕ} {L T : Subgroup G} (hT : IsPGroup p T)
    (hTL : T ≤ Subgroup.normalizer (L : Set G)) {x : G} (hx : x ∈ L ⊔ T) : ∃ k : ℕ, x ^ p ^ k ∈ L := by
  have h_mem_mul : x ∈ (T : Set G) * (L : Set G) := by
    rw [← _root_.Subgroup.coe_mul_of_left_le_normalizer_right T L hTL, sup_comm]
    exact hx
  have h_pow_mem (t : G) (ht : t ∈ T) (l : G) (hl : l ∈ L) (k : ℕ) (hk : t ^ p ^ k = 1) : (t * l) ^ p ^ k ∈ L := by
    simpa [hk] using Subgroup.pow_inv_mul_mul_pow_mem (hTL ht) hl (p ^ k)
  have h_exists (t : G) (ht : t ∈ T) : ∃ k : ℕ, t ^ p ^ k = 1 := by
    simpa [Subtype.ext_iff] using hT ⟨t, ht⟩
  show ∃ k : ℕ, x ^ p ^ k ∈ L
  obtain ⟨t, ht, l, hl, rfl⟩ := h_mem_mul
  obtain ⟨k, hk⟩ := h_exists t ht
  exact ⟨k, h_pow_mem t ht l hl k hk⟩

open scoped _root_.Pointwise in
/-- If a `p`-group `H` normalizes `K` and centralizes only the element 1 of it, then the order of `K` is 1 modulo `p`. (CFSG:
`GroupTheory.card_modEq_one_of_isPGroup_normalizes_of_inf_centralizer_eq_bot`) -/
theorem IsPGroup.card_modEq_one_of_disjoint_centralizer {p : ℕ} [Fact p.Prime] {H K : Subgroup G} [Finite K] (hH : IsPGroup p H)
    (hHK : H ≤ Subgroup.normalizer (K : Set G)) (h : Disjoint K (Subgroup.centralizer (H : Set G))) : Nat.card K ≡ 1 [MOD p] := by
  let _ : MulDistribMulAction H K := .compHom K ((K.normalizerMonoidHom).comp (Subgroup.inclusion hHK))
  have h_coe (g : H) (k : K) : ((g • k : K) : G) = g * k * (g : G)⁻¹ := rfl
  have h_mem (k : K) (hk : k ∈ MulAction.fixedPoints H K) : (k : G) ∈ Subgroup.centralizer (H : Set G) :=
    _root_.Subgroup.mem_centralizer_iff.2 fun g hg => mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val (hk ⟨g, hg⟩))
  have h_eq_one (k : K) (hk : k ∈ MulAction.fixedPoints H K) : k = 1 :=
    Subtype.ext (_root_.Subgroup.disjoint_def.1 h k.2 (h_mem k hk))
  have h_fixedPoints : MulAction.fixedPoints H K = {1} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨fun g => smul_one g, h_eq_one⟩
  show Nat.card K ≡ 1 [MOD p]
  simpa [h_fixedPoints] using hH.card_modEq_card_fixedPoints K

end Paclib
