/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2026 Samuel Schlesinger.
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Analysis.SpecialFunctions.Log.Basic`.

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

open _root_.Real Filter

/-- The logarithm lies below its tangent at `x`. (crypto-notes: `Real.log_sub_log_le`) -/
theorem Real.log_sub_log_le_sub_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log y - log x ≤ (y - x) / x := by
  rw [← log_div hy.ne' hx.ne', sub_div, div_self hx.ne']; exact log_le_sub_one_of_pos (div_pos hy hx)

/-- (crypto-notes: `Real.log_two_pos`) -/
theorem Real.log_two_pos : 0 < log 2 := log_pos one_lt_two

/-- The easy half of Stirling's formula. (CSLib: `mul_log_sub_le_log_factorial`) -/
theorem Nat.mul_log_sub_le_log_factorial (n : ℕ) : n * Real.log n - n ≤ Real.log n.factorial := by
  have h_pow_pos : (0 : ℝ) < n ^ n := n.eq_zero_or_pos.elim (fun h => by simp [h]) fun h => by positivity
  have h_log_le : Real.log ((n : ℝ) ^ n / n.factorial) ≤ n :=
    (Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n)).trans_eq (Real.log_exp _)
  have h_log_eq : Real.log ((n : ℝ) ^ n / n.factorial) = n * Real.log n - Real.log n.factorial := by
    rw [Real.log_div h_pow_pos.ne' (by positivity), Real.log_pow]
  show n * Real.log n - n ≤ Real.log n.factorial
  linarith

end Paclib
