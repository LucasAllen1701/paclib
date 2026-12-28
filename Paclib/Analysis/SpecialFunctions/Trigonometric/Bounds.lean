/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Real _root_.Finset _root_.Filter _root_.Topology in
open Complex (I mul_im) in
open Real (cot) in
open scoped _root_.Real in
/-- For `0 < θ < π` one has `cot θ ≤ 1 / θ`. (abc-lean: `Real.cot_le_inv`) -/
theorem Real.cot_le_inv {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < π) :
    cot θ ≤ θ⁻¹ := by
  have concave : cos θ ≤ slope sin 0 θ := strictConcaveOn_sin_Icc.concaveOn.le_slope_of_hasDerivAt
    (by simp [pi_nonneg]) ⟨hθ₀.le, hθ.le⟩ hθ₀ (hasDerivAt_sin θ)
  have sin_pos := sin_pos_of_pos_of_lt_pi hθ₀ hθ
  show cot θ ≤ θ⁻¹
  grw [cot_eq_cos_div_sin, concave]
  simp [slope, field]

end Paclib
