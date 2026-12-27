/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Analysis.SpecialFunctions.Sigmoid`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `Real.sigmoid_sub_log`) -/
theorem Real.sigmoid_sub_log {a : ℝ} (ha : 0 < a) (x : ℝ) : Real.sigmoid (x - Real.log a) = Real.exp x / (a + Real.exp x) := by
  rw [Real.sigmoid_def, neg_sub, Real.exp_sub, Real.exp_log ha]
  field_simp
  ring

end Paclib
