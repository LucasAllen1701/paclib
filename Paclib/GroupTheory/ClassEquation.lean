/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.
-/
import Mathlib.GroupTheory.ClassEquation
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.ClassEquation`

## From CFSG

The lemmas marked "CFSG" are adapted from AxiomMath's formalization of the classification of finite simple groups, which is under the
Apache 2.0 licence, as paclib is. `docs/cfsg.md` says how they were chosen.
-/

namespace Paclib

variable {G : Type*} [Group G]

/-- If the classes of the `r i` are different and together as large as `s`, then every element of `s` is conjugate to one of the `r i`.
(CFSG: `GroupTheory.exists_isConj_of_sum_eq`, where the centralizers have different sizes) -/
theorem exists_isConj_of_ncard_le_sum_index {ι : Type*} [Fintype ι] {r : ι → G} {s : Set G}
    (hfin : s.Finite) (hs : ∀ x ∈ s, ∀ y, IsConj x y → y ∈ s) (hr : ∀ i, r i ∈ s) (hne : Pairwise fun i j => ¬ IsConj (r i) (r j))
    (hsum : s.ncard ≤ ∑ i, (Subgroup.centralizer {r i}).index) {x : G} (hx : x ∈ s) : ∃ i, IsConj (r i) x := by
  have h_conjugatesOf_subset (i : ι) : conjugatesOf (r i) ⊆ s := fun y hy => hs _ (hr i) y hy
  have h_subset : ⋃ i, conjugatesOf (r i) ⊆ s := Set.iUnion_subset h_conjugatesOf_subset
  have h_disjoint : Pairwise (Function.onFun Disjoint fun i => conjugatesOf (r i)) := fun i j hij =>
    Set.disjoint_left.2 fun y hi hj => hne hij (IsConj.trans hi (IsConj.symm hj))
  have h_ncard : (⋃ i, conjugatesOf (r i)).ncard = ∑ i, (Subgroup.centralizer {r i}).index := by
    rw [Set.ncard_iUnion_of_finite (fun i => hfin.subset (h_conjugatesOf_subset i)) h_disjoint, finsum_eq_sum_of_fintype]
    simp only [_root_.Subgroup.index_centralizer_eq_ncard]
  have h_eq : ⋃ i, conjugatesOf (r i) = s := Set.eq_of_subset_of_ncard_le h_subset (hsum.trans_eq h_ncard.symm) hfin
  have h_mem : x ∈ ⋃ i, conjugatesOf (r i) := h_eq ▸ hx
  show ∃ i, IsConj (r i) x
  exact Set.mem_iUnion.1 h_mem

end Paclib
