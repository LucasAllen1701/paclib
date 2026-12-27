/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Analysis.Complex.Exponential

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Analysis.Complex.Exponential`.
-/

namespace Paclib

open _root_.Real Filter

/-- (crypto-notes: `Cryptography.exp_neg_le_one_div_two_pow`) -/
theorem Real.exp_neg_le_one_div_two_pow {x : ℝ} {k : ℕ} (h : k ≤ x) : exp (-x) ≤ 1 / 2 ^ k := by
  rw [exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc (2 : ℝ) ^ k ≤ exp 1 ^ k := pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp 1]) _
    _ ≤ _ := by rwa [← exp_nat_mul, mul_one, exp_le_exp]

/-- (crypto-notes: `Real.exp_le_quadratic_of_nonpos`) -/
theorem Real.exp_le_one_add_add_sq_div_two {x : ℝ} (hx : x ≤ 0) : exp x ≤ 1 + x + x ^ 2 / 2 := by
  have h := quadratic_le_exp_of_nonneg (neg_nonneg.2 hx)
  have h_one_add_add_sq_div_two_nonneg : 0 ≤ 1 + x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x + 1)]
  show exp x ≤ 1 + x + x ^ 2 / 2
  refine le_of_mul_le_mul_right ?_ (exp_pos (-x))
  rw [← exp_add, add_neg_cancel, exp_zero]
  linarith [mul_le_mul_of_nonneg_left h h_one_add_add_sq_div_two_nonneg, sq_nonneg (x ^ 2)]

end Paclib
