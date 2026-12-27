/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.
-/
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Combinatorics.SimpleGraph.Diam`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `diam_eq_zero_of_subsingleton`) -/
theorem SimpleGraph.diam_eq_zero_of_subsingleton {V : Type*} [Subsingleton V] (G : SimpleGraph V) : G.diam = 0 := by
  simp [SimpleGraph.diam, SimpleGraph.ediam_eq_zero_iff_subsingleton.2 ‹_›]

end Paclib
