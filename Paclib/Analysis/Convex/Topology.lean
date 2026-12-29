/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Analysis.Convex.Topology
import Paclib.Data.Set.Finite.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Analysis.Convex.Topology`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- In finite dimension the convex hull of a compact set is compact. (abc-lean:
`IsCompact.convexHull`) -/
theorem IsCompact.convexHull {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) :
    IsCompact (_root_.convexHull ℝ K) := by
  let ι := Fin (Module.finrank ℝ E + 1)
  let simplex : Set (ι → ℝ) := _root_.convexHull ℝ (.range (Pi.single · 1))
  have hull (z : ι → E) : (fun w => ∑ i, w i • z i) '' simplex = _root_.convexHull ℝ (.range z) := by
    simpa [← Set.range_comp'] using!
      (Fintype.linearCombination ℝ z).image_convexHull (.range (Pi.single · 1))
  have compact : IsCompact (⋃ z ∈ Set.univ.pi fun _ : ι => K, _root_.convexHull ℝ (.range z)) := by
    simp only [← hull, Set.iUnion_image_right, ← Set.image_prod]
    exact (((Set.finite_range _).isCompact_convexHull ℝ).prod
      (isCompact_univ_pi fun _ => hK)).image (by fun_prop)
  have h_exists_of_mem_convexHull_real (x : E) (hx : x ∈ (_root_.convexHull ℝ) K) :
      ∃ t : Finset E, AffineIndependent ℝ ((↑) : t → E) ∧ ↑t ⊆ K ∧ x ∈ _root_.convexHull ℝ ↑t := by
    simpa using convexHull_eq_union.le hx
  have few (t : Finset E) (independent : AffineIndependent ℝ (P := E) (ι := ↥t) (Subtype.val (p := fun x => x ∈ t))) :
      (t : Set E).ncard ≤ Module.finrank ℝ E + 1 := by
    grw [Set.ncard_coe_finset, ← Fintype.card_coe, independent.card_le_finrank_succ,
      Submodule.finrank_le]
  show IsCompact (_root_.convexHull ℝ K)
  convert compact
  refine subset_antisymm (fun x hx => ?_)
    (by simp +contextual [convexHull_mono, Set.range_subset_iff])
  obtain ⟨t, independent, subset, mem⟩ := h_exists_of_mem_convexHull_real x hx
  obtain ⟨z, eq⟩ := Paclib.Set.Finite.exists_range_eq t.finite_toSet (convexHull_nonempty_iff.1 ⟨x, mem⟩) (few t independent)
  exact Set.mem_iUnion₂.2 ⟨z, fun i _ => subset (eq.le ⟨i, rfl⟩), by rwa [eq]⟩

end Paclib
