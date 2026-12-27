/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.MeasureTheory.Integral.Bochner.Basic`.
-/

namespace Paclib

open _root_.MeasureTheory Set
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}

/-- (crypto-notes: `MeasureTheory.integral_congr`) -/
theorem MeasureTheory.integral_congr (h : ∀ a, f a = g a) : ∫ a, f a ∂μ = ∫ a, g a ∂μ := by simp [h]

/-- (crypto-notes: `MeasureTheory.abs_integral_le_of_abs_le`) -/
theorem MeasureTheory.abs_integral_le_of_abs_le (hg : Integrable g μ) (h : ∀ a, |f a| ≤ g a) : |∫ a, f a ∂μ| ≤ ∫ a, g a ∂μ :=
  norm_integral_le_of_norm_le (f := f) hg (.of_forall h)

/-- (crypto-notes: `MeasureTheory.abs_integral_le_const`) -/
theorem MeasureTheory.abs_integral_le_const [IsProbabilityMeasure μ] {C : ℝ} (h : ∀ a, |f a| ≤ C) : |∫ a, f a ∂μ| ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (f := f) (μ := μ) (.of_forall h)

end Paclib
