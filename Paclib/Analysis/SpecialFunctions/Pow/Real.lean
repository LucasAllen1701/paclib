/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Analysis.SpecialFunctions.Pow.Real`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Real.rpow_mul_rpow_le_rpow {b x y z : ℝ} (hb : 1 ≤ b) (h : x + y ≤ z) : b ^ x * b ^ y ≤ b ^ z :=
  (Real.rpow_add (zero_lt_one.trans_le hb) x y).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hb h)

/-- (A5: 2 statements, found 4 times in Anthropic ETH) -/
theorem Real.rpow_mul_rpow {b x y z : ℝ} (hb : 0 < b) (h : x + y = z) : b ^ x * b ^ y = b ^ z :=
  h ▸ (Real.rpow_add hb x y).symm

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Real.rpow_one_div_natCast_pow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) : (x ^ (1 / (n : ℝ))) ^ n = x := by
  rw [one_div]
  exact Real.rpow_inv_natCast_pow hx hn

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Real.exists_add_two_pow_le_mul_two_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ n : ℕ, ((n : ℝ) + 2) ^ k ≤ C * 2 ^ (ε * n) := by
  let c := ε * Real.log 2
  have h_pos : 0 < c := mul_pos hε (Real.log_pos one_lt_two)
  have h_mul_natCast_add_two_pow_le (n : ℕ) : (c * (n + 2)) ^ k ≤ k.factorial * Real.exp (c * (n + 2)) :=
    (div_le_iff₀' (Nat.cast_pos.2 k.factorial_pos)).1 (Real.pow_div_factorial_le_exp _ (by positivity) k)
  have h_exp_mul_natCast_add_two (n : ℕ) : Real.exp (c * (n + 2)) = Real.exp (2 * c) * 2 ^ (ε * n) := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]; congr 1; simp only [c]; ring
  have h_natCast_add_two_pow_le (n : ℕ) : ((n : ℝ) + 2) ^ k ≤ k.factorial * Real.exp (2 * c) / c ^ k * 2 ^ (ε * n) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos h_pos k), ← mul_pow, mul_assoc _ (Real.exp _), ← h_exp_mul_natCast_add_two]; exact h_mul_natCast_add_two_pow_le n
  have h_natCast_le (C : ℕ) (hC : k.factorial * Real.exp (2 * c) / c ^ k ≤ C) (n : ℕ) : ((n : ℝ) + 2) ^ k ≤ C * 2 ^ (ε * n) :=
    (h_natCast_add_two_pow_le n).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg zero_le_two _))
  show ∃ C : ℕ, ∀ n : ℕ, ((n : ℝ) + 2) ^ k ≤ C * 2 ^ (ε * n)
  obtain ⟨C, hC⟩ := exists_nat_ge (k.factorial * Real.exp (2 * c) / c ^ k)
  exact ⟨C, h_natCast_le C hC⟩

end Paclib
