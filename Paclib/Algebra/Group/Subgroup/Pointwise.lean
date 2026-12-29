/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/Stacks (commit d759079), Apache 2.0.
-/
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Group.Subgroup.Pointwise`

## From Stacks

The lemmas marked "Stacks" are adapted from the `StacksCore` part of AxiomMath's formalization of the Stacks project, which is under the
Apache 2.0 licence, as paclib is. `docs/stacks.md` says how they were chosen.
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

end Paclib
