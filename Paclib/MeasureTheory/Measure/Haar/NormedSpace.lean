/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.MeasureTheory.Measure.Haar.NormedSpace`.
-/

namespace Paclib

open _root_.MeasureTheory Set
variable {α : Type*} [MeasurableSpace α] {f : α → ℝ}

/-- `f` need not be measurable, and `a` can be zero. (crypto-notes: `MeasureTheory.integral_comp_affine`) -/
theorem MeasureTheory.integral_comp_affine {f : ℝ → ℝ} (a b : ℝ) : ∫ x, f (a * x + b) = |a|⁻¹ * ∫ x, f x := by
  rw [Measure.integral_comp_mul_left (fun y => f (y + b)), integral_add_right_eq_self, abs_inv, smul_eq_mul]

end Paclib
