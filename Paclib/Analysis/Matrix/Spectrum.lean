/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Analysis.Matrix.Spectrum`.
-/

namespace Paclib

open _root_.Matrix
open scoped ComplexOrder
open RCLike (re)
variable {𝕜 n : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} {f : ℝ → ℝ}
variable [Fintype n] [DecidableEq n]

/-- (crypto-notes: `Matrix.IsHermitian.sum_eigenvalues`) -/
theorem Matrix.IsHermitian.sum_univ_eigenvalues (hA : A.IsHermitian) : ∑ i, hA.eigenvalues i = re A.trace := by
  rw [hA.trace_eq_sum_eigenvalues, map_sum]; simp

/-- Every function is continuous on the spectrum of a matrix, which is finite. -/
theorem Matrix.continuousOn_spectrum (A : Matrix n n 𝕜) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  A.finite_real_spectrum.continuousOn f

end Paclib
