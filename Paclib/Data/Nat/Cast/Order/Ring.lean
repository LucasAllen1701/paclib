/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Nat.Cast.Order.Ring`.
-/

namespace Paclib

/-- (A5: 3 statements, found 8 times in Anthropic ETH) -/
theorem mul_natCast_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] {a : R} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ a * n := mul_nonneg ha n.cast_nonneg

/-- (A5: found 3 times in Anthropic ETH) -/
theorem one_add_mul_natCast_pos {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {a : R}
    (ha : 0 ≤ a) (n : ℕ) : 0 < 1 + a * n :=
  add_pos_of_pos_of_nonneg one_pos (mul_natCast_nonneg ha n)

/-- (A5: found 2 times in Anthropic ETH) -/
theorem natCast_add_pos {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {a : R} (ha : 0 < a) (n : ℕ) :
    0 < n + a := add_pos_of_nonneg_of_pos n.cast_nonneg ha

/-- (A5: 2 statements, found 7 times in Anthropic ETH) -/
theorem Nat.natCast_lt_two_pow {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] (n : ℕ) :
    (n : R) < 2 ^ n := by exact_mod_cast n.lt_two_pow_self

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.natCast_pow_le_natCast {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {a b k : ℕ} (h : a ^ k ≤ b) :
    (a : R) ^ k ≤ b := by exact_mod_cast h

/-- (A5: 2 statements, found 4 times in Anthropic ETH, Anthropic VP ≠ VNP) -/
theorem Nat.natCast_le_natCast_mul_natCast {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {a b c : ℕ} (h : a ≤ b * c) :
    (a : R) ≤ b * c := by exact_mod_cast h

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem Nat.natCast_mul_natCast_mono {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {a b c d : ℕ}
    (h : a * b ≤ c * d) : (a : R) * b ≤ c * d := by exact_mod_cast h

/-- (A5: found 3 times in Anthropic ETH) -/
theorem Nat.cast_le_mul_cast_div_add_one {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {d : ℕ}
    (hd : 0 < d) (n : ℕ) : (n : R) ≤ d * ((n / d + 1 : ℕ) : R) := by
  exact_mod_cast (Nat.lt_mul_div_succ n hd).le

end Paclib
