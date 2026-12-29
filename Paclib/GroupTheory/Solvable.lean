/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.
-/
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.Solvable`

## From CFSG

The lemmas marked "CFSG" are adapted from AxiomMath's formalization of the classification of finite simple groups, which is under the
Apache 2.0 licence, as paclib is. `docs/cfsg.md` says how they were chosen.
-/

namespace Paclib

variable {G : Type*} [Group G]

/-- If `H` normalizes `K` and both are solvable, then `H ⊔ K` is solvable. (CFSG: `GroupTheory.isSolvable_sup_of_isPGroup_of_le_normalizer`,
for a 2-group `H` in a finite group) -/
theorem Subgroup.isSolvable_sup {H K : Subgroup G} [Group.IsSolvable H] [Group.IsSolvable K]
    (h : H ≤ Subgroup.normalizer (K : Set G)) : Group.IsSolvable (H ⊔ K : Subgroup G) := by
  have h_normal : (K.subgroupOf (H ⊔ K)).Normal := _root_.Subgroup.normal_subgroupOf_sup_of_le_normalizer h
  have h_normal' : (K.subgroupOf H).Normal := _root_.Subgroup.normal_subgroupOf_of_le_normalizer h
  have h_subgroupOf : Group.IsSolvable (K.subgroupOf (H ⊔ K)) :=
    Group.isSolvable_of_isSolvable_injective (f := (Subgroup.subgroupOfEquivOfLe (le_sup_right : K ≤ H ⊔ K)).toMonoidHom)
      (MulEquiv.injective _)
  have h_quotient : Group.IsSolvable ((H ⊔ K : Subgroup G) ⧸ K.subgroupOf (H ⊔ K)) :=
    Group.isSolvable_of_surjective (f := (QuotientGroup.quotientInfEquivProdNormalizerQuotient H K h).toMonoidHom)
      (MulEquiv.surjective _)
  show Group.IsSolvable (H ⊔ K : Subgroup G)
  exact Group.isSolvable_of_subgroup_quotient (K.subgroupOf (H ⊔ K))

end Paclib
