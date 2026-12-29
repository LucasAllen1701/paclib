/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.
-/
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Group.Subgroup.Ker`

## From CFSG

The lemmas marked "CFSG" are adapted from AxiomMath's formalization of the classification of finite simple groups, which is under the
Apache 2.0 licence, as paclib is. `docs/cfsg.md` says how they were chosen.
-/

namespace Paclib

variable {G N : Type*} [Group G] [Group N]

/-- `comap f` is left adjoint to `map f` for subgroups `T` that contain the kernel and `H` in the range. (CFSG:
`subgroupOf_le_iff_le_map_subtype`, for the inclusion of a subgroup) -/
theorem Subgroup.comap_le_iff_le_map {f : G →* N} {T : Subgroup G} {H : Subgroup N} (hT : f.ker ≤ T) (hH : H ≤ f.range) :
    H.comap f ≤ T ↔ H ≤ T.map f := by
  nth_rw 2 [← _root_.Subgroup.map_comap_eq_self hH]
  rw [_root_.Subgroup.map_le_map_iff, sup_eq_left.2 hT]

/-- The preimage of a supremum under an injective map is the supremum of the preimages, if all the subgroups are in the range.
(CFSG: `subgroupOf_iSup`, for the inclusion of a subgroup) -/
theorem Subgroup.comap_iSup_of_injective {ι : Sort*} {f : G →* N} (hf : Function.Injective f) {S : ι → Subgroup N}
    (hS : ∀ i, S i ≤ f.range) : (⨆ i, S i).comap f = ⨆ i, (S i).comap f := by
  have h_map (i : ι) : ((S i).comap f).map f = S i := _root_.Subgroup.map_comap_eq_self (hS i)
  have h_map_iSup : (⨆ i, (S i).comap f).map f = ⨆ i, S i := by simp only [_root_.Subgroup.map_iSup, h_map]
  show (⨆ i, S i).comap f = ⨆ i, (S i).comap f
  rw [← h_map_iSup, _root_.Subgroup.comap_map_eq_self_of_injective hf]

/-- A subgroup that meets the kernel trivially has as many elements as its image. (CFSG: `card_map_eq_card_of_inf_ker_eq_bot`) -/
theorem Subgroup.card_map_of_disjoint_ker {f : G →* N} {H : Subgroup G} (h : Disjoint H f.ker) : Nat.card (H.map f) = Nat.card H := by
  have h_injective : Function.Injective (f.domRestrict H) := by
    rwa [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_domRestrict, _root_.Subgroup.subgroupOf_eq_bot, disjoint_comm]
  have h_range : (f.domRestrict H).range = H.map f := MonoidHom.domRestrict_range H f
  show Nat.card (H.map f) = Nat.card H
  rw [← h_range]
  exact (Nat.card_congr (MonoidHom.ofInjective h_injective).toEquiv).symm

end Paclib
