/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Combinatorics.SimpleGraph.Girth`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `isIndepSet_neighborSet_of_four_le_girth` is one direction, with
`SimpleGraph.isIndepSet_neighborSet_of_triangleFree`) -/
theorem SimpleGraph.three_lt_egirth_iff {V : Type*} {G : SimpleGraph V} : 3 < G.egirth ↔ G.CliqueFree 3 := by
  have h_mp (h : 3 < G.egirth) : G.CliqueFree 3 := fun s hs => by
    obtain ⟨u, w, hw, h_length⟩ := SimpleGraph.is3Clique_iff_exists_cycle_length_three.1 ⟨s, hs⟩
    exact (hw.egirth_le_length.trans_eq (congrArg Nat.cast h_length)).not_gt h
  have h_not_isAcyclic (h : 3 = G.egirth) : ¬G.IsAcyclic := fun h_acyclic => by
    simp [SimpleGraph.egirth_eq_top.2 h_acyclic] at h
  have h_ne (h : G.CliqueFree 3) : 3 ≠ G.egirth := fun h_eq => by
    obtain ⟨u, w, hw, h_length⟩ := SimpleGraph.exists_egirth_eq_length.2 (h_not_isAcyclic h_eq)
    exact (SimpleGraph.is3Clique_iff_exists_cycle_length_three.2 ⟨u, w, hw, by exact_mod_cast (h_eq.trans h_length).symm⟩).elim h
  show 3 < G.egirth ↔ G.CliqueFree 3
  exact ⟨h_mp, fun h => G.three_le_egirth.lt_of_ne (h_ne h)⟩

end Paclib
