/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.Ring.Nat
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.Ring.Nat`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.lt_div_add_one_mul {b : ℕ} (hb : 0 < b) (a : ℕ) : a < (a / b + 1) * b :=
  (Nat.lt_mul_div_succ a hb).trans_eq (mul_comm _ _)

/-- (A5: found 4 times in Anthropic VP ≠ VNP) -/
theorem Nat.mul_le_mul_comm {b c : ℕ} (h : c ≤ b) (a : ℕ) : c * a ≤ a * b :=
  (Nat.mul_le_mul_right a h).trans_eq (mul_comm b a)

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem Nat.mul_add_two_mul_le {a L u : ℕ} (h : a < L) : a * u + 2 * u ≤ (L + 1) * u :=
  (add_mul a 2 u).symm.trans_le (Nat.mul_le_mul_right u (by omega))

/-- (A5: found 4 times in Anthropic VP ≠ VNP) -/
theorem Nat.mul_mul_sub (a b c h : ℕ) : a * (b * h - c) = b * (h * a) - c * a := by
  rw [Nat.mul_sub, mul_comm a c, mul_left_comm, mul_comm a h]

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.mul_add_mul_mul_le_two_mul_mul {k t : ℕ} (h : k ^ 2 ≤ t) (n : ℕ) : n * t + k * (k * n) ≤ 2 * n * t := by
  nlinarith

/-- (A5: 4 statements, found 14 times in Anthropic VP ≠ VNP) -/
theorem Nat.mul_pow_le_pow_add {c x k : ℕ} (h : c ≤ x) (hk : k ≠ 0) (a : ℕ) : c * x ^ a ≤ x ^ (a + k) := by
  have h_le_pow : c ≤ x ^ k := h.trans (Nat.le_self_pow hk x)
  show c * x ^ a ≤ x ^ (a + k)
  exact (Nat.mul_le_mul_right _ h_le_pow).trans_eq (by rw [pow_add, mul_comm])

/-- (A5: found 2 times in OpenAI SAT) -/
theorem Nat.pow_add_pow_lt_pow {b i j n : ℕ} (hb : 2 < b) (hi : i < n) (hj : j < n) : b ^ i + b ^ j < b ^ n := by
  have h_pow_le : b ^ i ≤ b ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_le_pow_sub_one : b ^ j ≤ b ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_pow_sub_one_pos : 0 < b ^ (n - 1) := Nat.pow_pos (by omega)
  have h_pow_eq_mul : b ^ n = b * b ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  show b ^ i + b ^ j < b ^ n
  nlinarith

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.two_mul_le_two_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  have h_two_mul_zero_le : 2 * 0 ≤ 2 ^ 0 := by
    simp
  have h_two_mul_add_one_le (n : ℕ) : 2 * (n + 1) ≤ 2 ^ (n + 1) := (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self).trans_eq (pow_succ' 2 n).symm
  show 2 * n ≤ 2 ^ n
  cases n with
  | zero => exact h_two_mul_zero_le
  | succ n => exact h_two_mul_add_one_le n

end Paclib
