/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Analysis.Complex.ExponentialBounds`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Real.exp_one_le_three : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)

/-- (A5: 2 statements, found 7 times in Anthropic ETH) -/
theorem Real.one_div_two_lt_log_two : 1 / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Real.sum_range_add_one_natCast_choose_le {n k : ℕ} (hk : 0 < k) (h : k ≤ n) :
    ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) ≤ (3 * n / k) ^ k := by
  have h_natCast_pos : (0 : ℝ) < n := Nat.cast_pos.2 (hk.trans_le h)
  have h_zero_lt : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h_natCast_div_natCast_le : (k : ℝ) / n ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 h) h_natCast_pos.le
  have h1 : ∀ i ∈ Finset.range (k + 1), ((k : ℝ) / n) ^ k * n.choose i ≤ ((k : ℝ) / n) ^ i * n.choose i := fun i hi =>
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) h_natCast_div_natCast_le (Finset.mem_range_succ_iff.1 hi)) (Nat.cast_nonneg _)
  have h2 : ∑ i ∈ Finset.range (k + 1), ((k : ℝ) / n) ^ i * n.choose i ≤ (k / n + 1) ^ n := by
    rw [add_pow]; simp only [one_pow, mul_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ => by positivity
  have h3 : ((k : ℝ) / n + 1) ^ n ≤ 3 ^ k := by
    calc ((k : ℝ) / n + 1) ^ n ≤ Real.exp (k / n) ^ n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n
      _ = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_div_cancel₀ _ h_natCast_pos.ne', mul_one]
      _ ≤ 3 ^ k := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_le_three k
  have h4 : ((k : ℝ) / n) ^ k * ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) ≤ 3 ^ k := by
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum h1).trans (h2.trans h3)
  have h5 : (3 * n / k : ℝ) ^ k = 3 ^ k / (k / n) ^ k := by rw [← div_pow, div_div_eq_mul_div]
  show ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) ≤ (3 * n / k) ^ k
  exact h5 ▸ (le_div_iff₀' (by positivity)).2 h4

end Paclib
