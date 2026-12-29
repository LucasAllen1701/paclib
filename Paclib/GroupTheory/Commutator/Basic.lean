/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.
-/
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.Commutator.Basic`

## From CFSG

The lemmas marked "CFSG" are adapted from AxiomMath's formalization of the classification of finite simple groups, which is under the
Apache 2.0 licence, as paclib is. `docs/cfsg.md` says how they were chosen.
-/

namespace Paclib

variable {G : Type*} [Group G]

open scoped commutatorElement in
/-- If `P` normalizes `R`, then the elements of `P` whose commutators with a set `S` are in `R` form a subgroup. (CFSG:
`GroupTheory.exists_subgroup_mem_iff_commutator_mem`, with `P` in place of `S`; the definitions `GroupTheory.commutatorCentralizerIn` and
`GroupTheory.commMemSubgroup` are two more cases) -/
theorem Subgroup.exists_mem_iff_commutatorElement_mem {P R : Subgroup G} (hPR : P ≤ Subgroup.normalizer (R : Set G)) (S : Set G) :
    ∃ D : Subgroup G, ∀ x, x ∈ D ↔ x ∈ P ∧ ∀ s ∈ S, ⁅x, s⁆ ∈ R := by
  have h_one : (1 : G) ∈ P ∧ ∀ s ∈ S, ⁅(1 : G), s⁆ ∈ R := by simp
  have h_mul {x y : G} (hx : x ∈ P ∧ ∀ s ∈ S, ⁅x, s⁆ ∈ R) (hy : y ∈ P ∧ ∀ s ∈ S, ⁅y, s⁆ ∈ R) :
      x * y ∈ P ∧ ∀ s ∈ S, ⁅x * y, s⁆ ∈ R := by
    refine ⟨mul_mem hx.1 hy.1, fun s hs => ?_⟩
    rw [commutatorElement_mul_left_eq_conj_mul]
    exact mul_mem ((_root_.Subgroup.mem_normalizer_iff.1 (hPR hx.1) _).1 (hy.2 s hs)) (hx.2 s hs)
  have h_inv {x : G} (hx : x ∈ P ∧ ∀ s ∈ S, ⁅x, s⁆ ∈ R) : x⁻¹ ∈ P ∧ ∀ s ∈ S, ⁅x⁻¹, s⁆ ∈ R := by
    refine ⟨inv_mem hx.1, fun s hs => ?_⟩
    rw [commutatorElement_inv_left, ← commutatorElement_inv]
    exact (_root_.Subgroup.mem_normalizer_iff''.1 (hPR hx.1) _).1 (inv_mem (hx.2 s hs))
  show ∃ D : Subgroup G, ∀ x, x ∈ D ↔ x ∈ P ∧ ∀ s ∈ S, ⁅x, s⁆ ∈ R
  exact ⟨{ carrier := {x | x ∈ P ∧ ∀ s ∈ S, ⁅x, s⁆ ∈ R}, one_mem' := h_one, mul_mem' := h_mul, inv_mem' := h_inv },
    fun _ => Iff.rfl⟩

open scoped commutatorElement in
/-- If `H` normalizes `A` and meets it trivially, then an element of `A` that normalizes `H` centralizes it. (CFSG:
`GroupTheory.inf_normalizer_eq_inf_centralizer_of_inf_eq_bot`) -/
theorem Subgroup.inf_normalizer_eq_inf_centralizer {A H : Subgroup G} (hAH : Disjoint A H)
    (hHA : H ≤ Subgroup.normalizer (A : Set G)) :
    A ⊓ Subgroup.normalizer (H : Set G) = A ⊓ Subgroup.centralizer (H : Set G) := by
  have h_le_left : ⁅A ⊓ Subgroup.normalizer (H : Set G), H⁆ ≤ A :=
    (_root_.Subgroup.commutator_mono inf_le_left le_rfl).trans (_root_.Subgroup.le_normalizer_iff_commutator_le_left.1 hHA)
  have h_le_right : ⁅A ⊓ Subgroup.normalizer (H : Set G), H⁆ ≤ H :=
    _root_.Subgroup.le_normalizer_iff_commutator_le_right.1 inf_le_right
  have h_eq_bot : ⁅A ⊓ Subgroup.normalizer (H : Set G), H⁆ = ⊥ := le_bot_iff.1 (hAH h_le_left h_le_right)
  have h_le : A ⊓ Subgroup.normalizer (H : Set G) ≤ A ⊓ Subgroup.centralizer (H : Set G) :=
    le_inf inf_le_left (_root_.Subgroup.commutator_eq_bot_iff_le_centralizer.1 h_eq_bot)
  show A ⊓ Subgroup.normalizer (H : Set G) = A ⊓ Subgroup.centralizer (H : Set G)
  exact le_antisymm h_le (inf_le_inf_left A (_root_.Subgroup.centralizer_le_normalizer _))

open scoped commutatorElement in
/-- The **three subgroups lemma** modulo a normal subgroup. -/
theorem Subgroup.commutator_commutator_le_of_rotate {K : Subgroup G} [K.Normal] {H₁ H₂ H₃ : Subgroup G}
    (h1 : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ K) (h2 : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ K) : ⁅⁅H₁, H₂⁆, H₃⁆ ≤ K := by
  have h_iff (A B C : Subgroup G) : ⁅⁅A, B⁆, C⁆ ≤ K ↔
      ⁅⁅A.map (QuotientGroup.mk' K), B.map (QuotientGroup.mk' K)⁆, C.map (QuotientGroup.mk' K)⁆ = ⊥ := by
    rw [← _root_.Subgroup.map_commutator, ← _root_.Subgroup.map_commutator, _root_.Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  show ⁅⁅H₁, H₂⁆, H₃⁆ ≤ K
  exact (h_iff _ _ _).2 (_root_.Subgroup.commutator_commutator_eq_bot_of_rotate ((h_iff _ _ _).1 h1) ((h_iff _ _ _).1 h2))

end Paclib
