/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.Order.Field.Basic`.
-/

namespace Paclib

/-- (A5: found 3 times in Anthropic ETH) -/
theorem Nat.cast_sub_cast_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ} (h : m ≤ n) :
    (0 : K) ≤ n - m := sub_nonneg.2 (Nat.cast_le.2 h)

/-- (A5: found 5 times in Anthropic ETH) -/
theorem div_mul_le_one_div {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a b c : K} (ha : a ≤ 1)
    (hb : 0 < b) (hc : 1 ≤ c) : a / (b * c) ≤ 1 / b :=
  div_le_div₀ zero_le_one ha hb (le_mul_of_one_le_right hb.le hc)

/-- (A5: found 3 times in Anthropic VP ≠ VNP) -/
theorem div_add_one_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a d : K} (ha : 0 ≤ a) (hd : 0 < d) :
    0 < d / (a + 1) := div_pos hd (add_pos_of_nonneg_of_pos ha one_pos)

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem mul_div_add_one_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a d : K} (ha : 0 ≤ a)
    (hd : 0 ≤ d) : a * (d / (a + 1)) ≤ d := by
  rw [mul_div_left_comm]
  exact mul_le_of_le_one_right hd (div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (add_nonneg ha zero_le_one))

/-- (A5: found 2 times in Anthropic ETH) -/
theorem nonneg_of_one_div_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a r : K} (ha : 0 ≤ a)
    (h : 1 / a ≤ r) : 0 ≤ r := (one_div_nonneg.2 ha).trans h

/-- (A5: found 2 times in Anthropic ETH) -/
theorem one_div_mul_le_of_le_mul {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a b c : K}
    (hb : 0 < b) (h : a ≤ b * c) : 1 / b * a ≤ c := by
  rw [one_div_mul_eq_div]
  exact (div_le_iff₀' hb).2 h

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.pos_and_pos_of_lt_div {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}
    (h : (0 : K) < m / n) : 0 < m ∧ 0 < n := by
  constructor <;> refine Nat.pos_of_ne_zero ?_ <;> rintro rfl <;> simp at h

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem mul_sq_add_sq_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {c : K} (hc : 0 ≤ c) (x y : K) :
    0 ≤ c * (x ^ 2 + y ^ 2) := mul_nonneg hc (add_nonneg (sq_nonneg x) (sq_nonneg y))

end Paclib
