/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Choose.Central`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Nat in
/-- An upper bound for the central binomial coefficient, of the right order.
(Tau Ceti: `Nat.centralBinom_mul_sqrt_le_four_pow`) -/
theorem Nat.centralBinom_mul_sqrt_le_four_pow (n : ℕ) :
    (n.centralBinom : ℝ) * √(2 * n + 1) ≤ 4 ^ n := by
  have h_zero : ((0 : ℕ).centralBinom : ℝ) ^ 2 * (2 * (0 : ℕ) + 1) ≤ 16 ^ 0 := by
    norm_num
  have h_rec (n : ℕ) : (n + 1 : ℝ) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
    exact_mod_cast succ_mul_centralBinom_succ n
  have h_succ (n : ℕ) (ih : (n.centralBinom : ℝ) ^ 2 * (2 * n + 1) ≤ 16 ^ n) :
      ((n + 1).centralBinom : ℝ) ^ 2 * (2 * (n + 1 : ℕ) + 1) ≤ 16 ^ (n + 1) := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (n + 1 : ℝ) ^ 2)
    push_cast
    rw [_root_.pow_succ 16]
    nlinarith [mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 16 * (n + 1 : ℝ) ^ 2),
      sq_nonneg (n.centralBinom : ℝ), congrArg (· ^ 2) (h_rec n)]
  have h_sq_mul_le : (n.centralBinom : ℝ) ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
    induction n with
    | zero => exact h_zero
    | succ n ih => exact h_succ n ih
  show (n.centralBinom : ℝ) * √(2 * n + 1) ≤ 4 ^ n
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    pow_right_comm]
  norm_num [h_sq_mul_le]

open _root_.Nat in
/-- An upper bound for the middle binomial coefficient, of the right order.
(Tau Ceti: `Nat.choose_middle_mul_sqrt_le_two_pow`) -/
theorem Nat.choose_middle_mul_sqrt_le_two_pow (k : ℕ) :
    (k.choose (k / 2) : ℝ) * √(k + 1) ≤ 2 ^ k := by
  have h_even (n : ℕ) : ((2 * n).choose (2 * n / 2) : ℝ) * √((2 * n : ℕ) + 1) ≤ 2 ^ (2 * n) := by
    convert centralBinom_mul_sqrt_le_four_pow n using 1 <;> norm_num [centralBinom, pow_mul]
  have h_centralBinom (n : ℕ) : (centralBinom (n + 1) : ℝ) = 2 * (2 * n + 1).choose n := by
    rw [centralBinom, mul_add_one, choose_succ_succ', choose_symm_half]
    push_cast
    ring
  have h_two_mul_le (n : ℕ) : 2 * ((2 * n + 1).choose n : ℝ) * √(2 * (n + 1) + 1) ≤ 4 ^ (n + 1) := by
    rw [← h_centralBinom]
    exact_mod_cast centralBinom_mul_sqrt_le_four_pow (n + 1)
  have h_sqrt_le (n : ℕ) : √((2 * n + 1 : ℝ) + 1) ≤ √(2 * (n + 1) + 1) := Real.sqrt_le_sqrt (by linarith)
  have h_le (n : ℕ) : ((2 * n + 1).choose n : ℝ) * √((2 * n + 1 : ℝ) + 1) ≤ 4 ^ n * 2 := by
    linarith [h_two_mul_le n, _root_.pow_succ (4 : ℝ) n, mul_le_mul_of_nonneg_left (h_sqrt_le n) (cast_nonneg (α := ℝ) ((2 * n + 1).choose n))]
  have h_div (n : ℕ) : (2 * n + 1) / 2 = n := by
    omega
  have h_odd (n : ℕ) : ((2 * n + 1).choose ((2 * n + 1) / 2) : ℝ) * √((2 * n + 1 : ℕ) + 1) ≤ 2 ^ (2 * n + 1) := by
    rw [h_div n, _root_.pow_succ, _root_.pow_mul]
    norm_num
    exact h_le n
  show (k.choose (k / 2) : ℝ) * √(k + 1) ≤ 2 ^ k
  obtain ⟨n, rfl | rfl⟩ := k.even_or_odd'
  · exact h_even n
  · exact h_odd n

end Paclib
