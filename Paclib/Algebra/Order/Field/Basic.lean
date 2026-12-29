/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Lemmas marked "crypto-notes" are adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd),
which is dual licensed, MIT or CC0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.Order.Field.Basic`.

## Found by the antiunifier

The lemmas marked "A4" are general forms of statements that repeat in Tao's measure theory companion
(`docs/A4.md`, `docs/exact-rule.md`).

## From the crypto-notes library

`docs/crypto-notes.md` says how the lemmas marked "crypto-notes" were chosen.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 3 times in Anthropic ETH) -/
theorem Nat.natCast_sub_natCast_nonneg {K : Type*} [Ring K] [PartialOrder K] [IsStrictOrderedRing K] {m n : ℕ} (h : m ≤ n) :
    (0 : K) ≤ n - m := sub_nonneg.2 (Nat.cast_le.2 h)

/-- (A5: found 5 times in Anthropic ETH) -/
theorem div_mul_le_one_div {K : Type*} [DivisionSemiring K] [LinearOrder K] [IsStrictOrderedRing K] {a b c : K} (ha : a ≤ 1)
    (hb : 0 < b) (hc : 1 ≤ c) : a / (b * c) ≤ 1 / b :=
  div_le_div₀ zero_le_one ha hb (le_mul_of_one_le_right hb.le hc)

/-- (A5: found 3 times in Anthropic VP ≠ VNP) -/
theorem div_add_one_pos {K : Type*} [DivisionSemiring K] [LinearOrder K] [IsStrictOrderedRing K] {a d : K} (ha : 0 ≤ a) (hd : 0 < d) :
    0 < d / (a + 1) := div_pos hd (add_pos_of_nonneg_of_pos ha one_pos)

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem mul_div_add_one_le {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] {a d : K} (ha : 0 ≤ a)
    (hd : 0 ≤ d) : a * (d / (a + 1)) ≤ d := by
  rw [mul_div_left_comm]
  exact mul_le_of_le_one_right hd (div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (add_nonneg ha zero_le_one))

/-- (A5: found 2 times in Anthropic ETH) -/
theorem nonneg_of_one_div_le {K : Type*} [DivisionSemiring K] [LinearOrder K] [IsStrictOrderedRing K] {a r : K} (ha : 0 ≤ a)
    (h : 1 / a ≤ r) : 0 ≤ r := (one_div_nonneg.2 ha).trans h

/-- (A5: found 2 times in Anthropic ETH) -/
theorem one_div_mul_le {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] {a b c : K}
    (hb : 0 < b) (h : a ≤ b * c) : 1 / b * a ≤ c := by
  rw [one_div_mul_eq_div]
  exact (div_le_iff₀' hb).2 h

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.pos_and_pos_of_lt_div {K : Type*} [DivisionSemiring K] [Preorder K] {m n : ℕ}
    (h : (0 : K) < m / n) : 0 < m ∧ 0 < n := by
  constructor <;> refine Nat.pos_of_ne_zero ?_ <;> rintro rfl <;> simp at h

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem mul_sq_add_sq_nonneg {K : Type*} [Ring K] [LinearOrder K] [IsOrderedRing K] {c : K} (hc : 0 ≤ c) (x y : K) :
    0 ≤ c * (x ^ 2 + y ^ 2) := mul_nonneg hc (add_nonneg (sq_nonneg x) (sq_nonneg y))

/-- (A4: `sub_sub_div_two_pos`) -/
theorem sub_div_pos {K : Type*} [DivisionRing K] [LinearOrder K] [IsStrictOrderedRing K] {a b c : K} (h : b < a) (hc : 0 < c) :
    0 < (a - b) / c := div_pos (sub_pos.2 h) hc

/-- (A4: `div_two_pow_add_one_nonneg`) -/
theorem div_pow_nonneg {K : Type*} [DivisionSemiring K] [LinearOrder K] [IsStrictOrderedRing K] {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (n : ℕ) : 0 ≤ a / b ^ n := div_nonneg ha (pow_nonneg hb n)

/-- (crypto-notes: `Cryptography.one_div_natCast_le`) -/
theorem one_div_natCast_le_one_div_natCast_right {K : Type*} [DivisionSemiring K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}
    (hm : 0 < m) (h : m ≤ n) : (1 / n : K) ≤ 1 / m := by gcongr

/-- A natural number other than `0` whose inverse is below one is at least two.
(Tau Ceti: `two_le_of_cast_inv_lt_one`) -/
theorem Nat.two_le_of_cast_inv_lt_one {α : Type*} [DivisionSemiring α] [Preorder α]
    {p : ℕ} (hp : p ≠ 0) (h : (p : α)⁻¹ < 1) : 2 ≤ p := by
  refine (Nat.two_le_iff p).2 ⟨hp, ?_⟩
  rintro rfl
  simp at h

/-- A fraction `b / M` with `b < M` is at most `1 - 1 / M`.
(Tau Ceti: `Nat.cast_div_le_one_sub_inv`) -/
theorem Nat.cast_div_le_one_sub_one_div {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {b M : ℕ} (hb : b < M) : (b : α) / M ≤ 1 - 1 / M := by
  rw [le_sub_iff_add_le, ← add_div, div_le_one (by exact_mod_cast (Nat.zero_le _).trans_lt hb)]
  exact_mod_cast hb

end Paclib
