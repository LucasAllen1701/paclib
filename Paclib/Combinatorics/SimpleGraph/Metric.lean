/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Combinatorics.SimpleGraph.Metric`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `edist_lt_iff_dist_lt`, there for adjacent vertices) -/
theorem SimpleGraph.Reachable.edist_lt_edist_iff {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Reachable u v) (w : V) :
    G.edist w u < G.edist w v ↔ G.dist w u < G.dist w v := by
  have h_not_reachable (hu : ¬G.Reachable w u) : ¬G.Reachable w v := fun hv => hu (hv.trans h.symm)
  have h_of_reachable (hu : G.Reachable w u) : G.edist w u < G.edist w v ↔ G.dist w u < G.dist w v := by
    rw [← hu.coe_dist_eq_edist, ← (hu.trans h).coe_dist_eq_edist, ENat.natCast_lt_natCast]
  have h_of_not_reachable (hu : ¬G.Reachable w u) : G.edist w u < G.edist w v ↔ G.dist w u < G.dist w v := by
    simp [SimpleGraph.edist_eq_top_of_not_reachable, SimpleGraph.dist_eq_zero_of_not_reachable, hu, h_not_reachable hu]
  show G.edist w u < G.edist w v ↔ G.dist w u < G.dist w v
  by_cases hu : G.Reachable w u
  · exact h_of_reachable hu
  · exact h_of_not_reachable hu

end Paclib
