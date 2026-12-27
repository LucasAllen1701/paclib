/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Analysis.SpecialFunctions.Log.Basic`.
-/

namespace Paclib

open _root_.Real Filter

/-- The logarithm lies below its tangent at `x`. (crypto-notes: `Real.log_sub_log_le`) -/
theorem Real.log_sub_log_le_sub_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log y - log x ≤ (y - x) / x := by
  rw [← log_div hy.ne' hx.ne', sub_div, div_self hx.ne']; exact log_le_sub_one_of_pos (div_pos hy hx)

/-- (crypto-notes: `Real.log_two_pos`) -/
theorem Real.log_two_pos : 0 < log 2 := log_pos one_lt_two

end Paclib
