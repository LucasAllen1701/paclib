/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.
-/
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Paclib.GroupTheory.GroupAction.Defs
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.GroupAction.Transitive`

## From CFSG

The lemmas marked "CFSG" are adapted from AxiomMath's formalization of the classification of finite simple groups, which is under the
Apache 2.0 licence, as paclib is. `docs/cfsg.md` says how they were chosen.
-/

namespace Paclib

variable {G : Type*} [Group G]

open scoped _root_.Pointwise in
/-- If `K` is transitive, then each element of the group is one of `K` times one that fixes `x`. (CFSG:
`GroupActions.mul_stabilizer_eq_univ`) -/
theorem MulAction.mul_stabilizer_eq_univ {X : Type*} [MulAction G X] (K : Subgroup G) [MulAction.IsPretransitive K X] (x : X) :
    (K : Set G) * (MulAction.stabilizer G x : Set G) = Set.univ := by
  have h_mem_stabilizer (g : G) (k : K) (hk : k • x = g • x) : (k : G)⁻¹ * g ∈ MulAction.stabilizer G x :=
    inv_mul_mem_stabilizer_iff.2 hk.symm
  have h_mem (g : G) : g ∈ (K : Set G) * (MulAction.stabilizer G x : Set G) := by
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K x (g • x)
    exact ⟨k, k.2, _, h_mem_stabilizer g k hk, mul_inv_cancel_left _ g⟩
  show (K : Set G) * (MulAction.stabilizer G x : Set G) = Set.univ
  exact Set.eq_univ_of_forall h_mem

open scoped _root_.Pointwise in
theorem MulAction.sup_stabilizer_eq_top {X : Type*} [MulAction G X] (K : Subgroup G) [MulAction.IsPretransitive K X] (x : X) :
    K ⊔ MulAction.stabilizer G x = ⊤ := by
  have h_mem_mul (g : G) : g ∈ (K : Set G) * (MulAction.stabilizer G x : Set G) :=
    (MulAction.mul_stabilizer_eq_univ K x).symm ▸ Set.mem_univ g
  have h_mem (g : G) : g ∈ K ⊔ MulAction.stabilizer G x := by
    obtain ⟨k, hk, a, ha, rfl⟩ := h_mem_mul g
    exact _root_.Subgroup.mul_mem_sup hk ha
  show K ⊔ MulAction.stabilizer G x = ⊤
  exact (_root_.Subgroup.eq_top_iff' _).2 h_mem

end Paclib
