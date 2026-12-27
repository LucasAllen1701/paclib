/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`.
-/

namespace Paclib

open _root_.Real Filter

/-- (crypto-notes: `sqrt_two_pi_pos`) -/
theorem Real.sqrt_two_mul_pi_pos : 0 < √(2 * π) := by positivity

end Paclib
