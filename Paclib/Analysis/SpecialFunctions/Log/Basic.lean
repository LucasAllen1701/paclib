/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2026 Samuel Schlesinger.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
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

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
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

open _root_.Real in
/-- A power `c ^ m` of a number `c ≥ 0` is at most `exp (m c)`, as `c ≤ exp c`. (abc-lean:
`Real.pow_le_exp_mul`) -/
theorem Real.pow_le_exp_natCast_mul {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    c ^ m ≤ exp (m * c) :=
  (pow_le_pow_left₀ hc (by linarith [add_one_le_exp c]) m).trans_eq (exp_nat_mul ..).symm

open _root_.Real in
/-- **Logarithms are negligible.** For `x, c ≥ 0` and `a > 0`, we have `c log x ≤ x / a + a c ^
2`. (abc-lean: `Real.mul_log_le_div_add`) -/
theorem Real.mul_log_le_div_add_mul_sq {x c a : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (ha : 0 < a) :
    c * log x ≤ x / a + a * c ^ 2 :=
  calc c * log x = 2 * c * log √x := by linear_combination -2 * c * log_sqrt hx
    _ ≤ 2 * c * √x := by grw [log_le_self (sqrt_nonneg x)]
    _ ≤ a * c ^ 2 + a⁻¹ * √x ^ 2 := two_mul_le_add_mul_sq ha
    _ = x / a + a * c ^ 2 := by rw [sq_sqrt hx, inv_mul_eq_div, add_comm]

open _root_.Real in
/-- (Tau Ceti: a step of `Real.sq_sub_le_mul_sub_mul_log_sub_log` and of `sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub`) -/
theorem Real.one_sub_div_le_log_sub_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 1 - y / x ≤ log x - log y := by
  simpa only [inv_div, log_div hx.ne' hy.ne'] using one_sub_inv_le_log_of_pos (div_pos hx hy)

open _root_.Real in
/-- (Tau Ceti: `Real.mul_sq_log_sub_log_le_sub_mul_log_sub_log`) -/
theorem Real.mul_sq_log_sub_log_le {x y m : ℝ} (hx : 0 < x) (hy : 0 < y) (hmx : m ≤ x) (hmy : m ≤ y) :
    m * (log x - log y) ^ 2 ≤ (x - y) * (log x - log y) := by
  have h_mul_log_sub_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : b * (log a - log b) ≤ a - b := by
    rw [← log_div ha.ne' hb.ne']
    calc b * log (a / b) ≤ b * (a / b - 1) := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ha hb)) hb.le
      _ = a - b := by field_simp
  have h_of_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : m ≤ b) (h : b ≤ a) :
      m * (log a - log b) ^ 2 ≤ (a - b) * (log a - log b) :=
    calc m * (log a - log b) ^ 2 ≤ b * (log a - log b) ^ 2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      _ = b * (log a - log b) * (log a - log b) := by ring
      _ ≤ (a - b) * (log a - log b) := mul_le_mul_of_nonneg_right (h_mul_log_sub_log_le ha hb) (sub_nonneg.2 (log_le_log hb h))
  have h_of_ge (h : x ≤ y) : m * (log x - log y) ^ 2 ≤ (x - y) * (log x - log y) := by
    linarith [h_of_le hy hx hmx h]
  show m * (log x - log y) ^ 2 ≤ (x - y) * (log x - log y)
  exact (le_total y x).elim (h_of_le hx hy hmy) h_of_ge

end Paclib
