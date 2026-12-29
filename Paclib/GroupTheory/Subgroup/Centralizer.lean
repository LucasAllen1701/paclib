/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.
-/
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.Subgroup.Centralizer`

## From CFSG

The lemmas marked "CFSG" are adapted from AxiomMath's formalization of the classification of finite simple groups, which is under the
Apache 2.0 licence, as paclib is. `docs/cfsg.md` says how they were chosen.
-/

namespace Paclib

variable {G : Type*} [Group G]

/-- What centralizes a supremum of subgroups is what centralizes each of them. (CFSG: `centralizer_sup_eq`, for two subgroups) -/
theorem Subgroup.centralizer_coe_iSup {ι : Sort*} (H : ι → Subgroup G) :
    Subgroup.centralizer ((⨆ i, H i : Subgroup G) : Set G) = ⨅ i, Subgroup.centralizer (H i : Set G) := by
  have h_le_iff (X : Subgroup G) : X ≤ Subgroup.centralizer ((⨆ i, H i : Subgroup G) : Set G) ↔
      X ≤ ⨅ i, Subgroup.centralizer (H i : Set G) := by
    rw [_root_.Subgroup.le_centralizer_iff, iSup_le_iff, le_iInf_iff]
    exact forall_congr' fun i => _root_.Subgroup.le_centralizer_iff
  show Subgroup.centralizer ((⨆ i, H i : Subgroup G) : Set G) = ⨅ i, Subgroup.centralizer (H i : Set G)
  exact eq_of_forall_le_iff h_le_iff

/-- (CFSG: `centralizer_sup_eq`) -/
theorem Subgroup.centralizer_coe_sup (H K : Subgroup G) :
    Subgroup.centralizer ((H ⊔ K : Subgroup G) : Set G) = Subgroup.centralizer (H : Set G) ⊓ Subgroup.centralizer (K : Set G) := by
  rw [sup_eq_iSup, Subgroup.centralizer_coe_iSup, iInf_bool_eq]
  rfl

open scoped _root_.Pointwise in
/-- An automorphism `φ` maps the centralizer of `s` to the centralizer of `φ • s`. -/
theorem Subgroup.centralizer_smul (φ : MulAut G) (s : Set G) : Subgroup.centralizer (φ • s) = φ • Subgroup.centralizer s := by
  have h_mul_eq_iff (x y : G) : φ y * x = x * φ y ↔ y * φ⁻¹ x = φ⁻¹ x * y := by
    rw [← φ.injective.eq_iff (a := y * _)]
    simp
  have h_mem_iff (x : G) : x ∈ Subgroup.centralizer (φ • s) ↔ φ⁻¹ • x ∈ Subgroup.centralizer s := by
    simp only [_root_.Subgroup.mem_centralizer_iff, ← Set.image_smul, Set.forall_mem_image, MulAut.smul_def, h_mul_eq_iff]
  show Subgroup.centralizer (φ • s) = φ • Subgroup.centralizer s
  ext x
  rw [h_mem_iff, _root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem]

open scoped _root_.Pointwise in
/-- Conjugate elements have centralizers of the same size. (CFSG: `GroupTheory.card_centralizer_eq_of_isConj`, for a finite group) -/
theorem IsConj.natCard_centralizer_singleton {x y : G} (h : IsConj x y) :
    Nat.card (Subgroup.centralizer {x}) = Nat.card (Subgroup.centralizer {y}) := by
  have h_conj (g : G) : Nat.card (Subgroup.centralizer {x}) = Nat.card (Subgroup.centralizer {g * x * g⁻¹}) := by
    rw [show ({g * x * g⁻¹} : Set G) = MulAut.conj g • {x} by simp, Subgroup.centralizer_smul]
    exact Nat.card_congr (_root_.Subgroup.equivSMul _ _).toEquiv
  show Nat.card (Subgroup.centralizer {x}) = Nat.card (Subgroup.centralizer {y})
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  exact h_conj g

end Paclib
