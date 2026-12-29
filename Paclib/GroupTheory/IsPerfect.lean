/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.
-/
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Paclib.GroupTheory.Commutator.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.IsPerfect`

## From CFSG

The lemmas marked "CFSG" are adapted from AxiomMath's formalization of the classification of finite simple groups, which is under the
Apache 2.0 licence, as paclib is. `docs/cfsg.md` says how they were chosen.
-/

namespace Paclib

variable {G N : Type*} [Group G] [Group N]

/-- A perfect subgroup with a solvable image lies in the kernel. -/
theorem Group.IsPerfect.le_ker {H : Subgroup G} [Group.IsPerfect H] {f : G →* N} [Group.IsSolvable (H.map f)] : H ≤ f.ker := by
  have h_isPerfect : Group.IsPerfect (H.map f) := .map f
  have h_not : ¬ Nontrivial (H.map f) := fun _ => Group.IsPerfect.not_isSolvable (H.map f) inferInstance
  show H ≤ f.ker
  rwa [_root_.Subgroup.nontrivial_iff_ne_bot, not_not, _root_.Subgroup.map_eq_bot_iff] at h_not

/-- (CFSG: `Subgroup.le_of_commutator_eq_self_of_isSolvable_quotient`) -/
theorem Group.IsPerfect.le_of_isSolvable_quotient {M H : Subgroup G} [M.Normal] [Group.IsSolvable (G ⧸ M)] [Group.IsPerfect H] :
    H ≤ M := by
  have h_le_ker : H ≤ (QuotientGroup.mk' M).ker := Group.IsPerfect.le_ker
  show H ≤ M
  rwa [QuotientGroup.ker_mk'] at h_le_ker

/-- (CFSG: `Subgroup.le_of_commutator_eq_self_of_index_eq_prime_pow`) -/
theorem Group.IsPerfect.le_of_index_eq_pow {M H : Subgroup G} [M.Normal] [Group.IsPerfect H] {p k : ℕ} [Fact p.Prime]
    (h : M.index = p ^ k) : H ≤ M := by
  have h_finite : Finite (G ⧸ M) := Nat.finite_of_card_ne_zero (h.trans_ne (pow_ne_zero k (Fact.out : p.Prime).ne_zero))
  have h_isNilpotent : Group.IsNilpotent (G ⧸ M) := (IsPGroup.of_card h).isNilpotent
  show H ≤ M
  exact Group.IsPerfect.le_of_isSolvable_quotient

/-- (CFSG: `Subgroup.le_of_commutator_eq_self_of_relIndex_eq_prime_pow`) -/
theorem Group.IsPerfect.le_of_relIndex_eq_pow {D C H : Subgroup G} [Group.IsPerfect H] {p k : ℕ} [Fact p.Prime]
    (hC : C ≤ Subgroup.normalizer (D : Set G)) (hH : H ≤ C) (h : D.relIndex C = p ^ k) : H ≤ D := by
  have h_normal : (D.subgroupOf C).Normal := _root_.Subgroup.normal_subgroupOf_of_le_normalizer hC
  have h_isPerfect : Group.IsPerfect (H.subgroupOf C) :=
    .ofSurjective (f := (Subgroup.subgroupOfEquivOfLe hH).symm.toMonoidHom) (MulEquiv.surjective _)
  have h_le : H.subgroupOf C ≤ D.subgroupOf C := Group.IsPerfect.le_of_index_eq_pow h
  show H ≤ D
  exact fun x hx => h_le (x := ⟨x, hH hx⟩) hx

open scoped commutatorElement in
/-- If a perfect subgroup `J` centralizes `⁅V, J⁆` modulo a normal subgroup `K`, then it centralizes `V` modulo `K`. (CFSG:
`GroupTheory.commutator_le_of_isPerfect_of_le` is a version with a solvable subgroup, where `K` need not be normal) -/
theorem Group.IsPerfect.commutator_le_of_commutator_commutator_le {V J K : Subgroup G} [K.Normal] [Group.IsPerfect J]
    (h : ⁅⁅V, J⁆, J⁆ ≤ K) : ⁅V, J⁆ ≤ K := by
  have h_le : ⁅⁅J, V⁆, J⁆ ≤ K := by rwa [_root_.Subgroup.commutator_comm J V]
  have h_commutator_le : ⁅⁅J, J⁆, V⁆ ≤ K := Subgroup.commutator_commutator_le_of_rotate h_le h
  show ⁅V, J⁆ ≤ K
  rwa [_root_.Subgroup.commutator_eq_self, _root_.Subgroup.commutator_comm] at h_commutator_le

end Paclib
