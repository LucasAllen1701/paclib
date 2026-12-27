/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Topology.Instances.Matrix`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `Matrix.GeneralLinearGroup.isOpen_setOf_isUnit`, there over `ℝ`) -/
theorem Matrix.isOpen_setOf_isUnit {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    [T1Space K] : IsOpen {A : Matrix n n K | IsUnit A} := by
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact isOpen_ne.preimage (Continuous.matrix_det continuous_id)

end Paclib
