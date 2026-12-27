/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.
-/
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Combinatorics.SimpleGraph.Matching`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `matching_card_bound` is the bound by the number of vertices) -/
theorem SimpleGraph.Subgraph.IsMatching.two_mul_ncard_edgeSet {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} (h : M.IsMatching)
    (hM : M.verts.Finite) : 2 * M.edgeSet.ncard = M.verts.ncard := by
  classical
  have := hM.fintype
  have h_ncard : M.edgeSet.ncard = M.coe.edgeFinset.card := by
    rw [← SimpleGraph.Subgraph.image_coe_edgeSet_coe, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have h_degree (v : M.verts) : M.coe.degree v = 1 :=
    (SimpleGraph.Subgraph.coe_degree M v).trans (SimpleGraph.Subgraph.isMatching_iff_forall_degree.1 h v v.2)
  have h_sum_degrees : ∑ _v : M.verts, 1 = 2 * M.coe.edgeFinset.card :=
    (Finset.sum_congr rfl fun v _ => by convert (h_degree v).symm).trans M.coe.sum_degrees_eq_twice_card_edges
  show 2 * M.edgeSet.ncard = M.verts.ncard
  rw [h_ncard, ← h_sum_degrees]
  simp

end Paclib
