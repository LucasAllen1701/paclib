/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.Group.Basic`.

## Found by the antiunifier

The lemmas marked "A4" are general forms of statements that repeat in Tao's measure theory companion
(`docs/A4.md`, `docs/exact-rule.md`).
-/

namespace Paclib

/-- (A5: found 2 times in OpenAI SAT) -/
theorem mul_mul_pow_pow {M : Type*} [CommMonoid M] (u v x : M) (k d : ℕ) :
    u * (v * x ^ k) ^ d = u * v ^ d * x ^ (k * d) := by
  rw [mul_pow, pow_mul, mul_assoc]

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem sub_ne_sub_left {G : Type*} [AddGroup G] {a b : G} (h : a ≠ b) (c : G) : a - c ≠ b - c :=
  fun h' => h (sub_left_injective h')

/-- (A5: found 2 times in Anthropic ETH) -/
theorem sub_add_sub_add {G : Type*} [AddCommGroup G] (s a b i : G) : s - (a + b - i) + a = s - b + i := by abel

/-- (A5: found 2 times in Anthropic ETH) -/
theorem neg_sub_add {G : Type*} [AddCommGroup G] (s i b : G) : -s - i + b = b - s - i := by abel

/-- (A4: `two_pow_add_one_mul`) -/
theorem pow_add_one_mul {M : Type*} [Monoid M] (a b : M) (n : ℕ) : a ^ (n + 1) * b = a * (a ^ n * b) := by
  rw [pow_succ', mul_assoc]

end Paclib
