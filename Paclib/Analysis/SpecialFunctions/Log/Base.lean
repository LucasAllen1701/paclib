/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Analysis.SpecialFunctions.Log.Base`.
-/

namespace Paclib

open _root_.Real Filter

/-- (crypto-notes: `Real.logb_one_div`) -/
theorem Real.logb_one_div (b x : ℝ) : logb b (1 / x) = -logb b x := by simp

/-- (crypto-notes: `Real.logb_mul_log`) -/
theorem Real.logb_mul_log {b x : ℝ} (hb : 1 < b) : logb b x * log b = log x := div_mul_cancel₀ _ (log_pos hb).ne'

/-- (crypto-notes: `Real.logb_two_le_logb_two`) -/
theorem Real.logb_two_le_logb_two {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : logb 2 x ≤ logb 2 y := logb_le_logb_of_le one_lt_two hx h

end Paclib
