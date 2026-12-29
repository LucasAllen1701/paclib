/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.Order.Ring.Defs`.

## Found by the antiunifier

The lemmas marked "A4" are general forms of statements that repeat in Tao's measure theory companion
(`docs/A4.md`, `docs/exact-rule.md`).

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: 6 statements, found 13 times in Anthropic ETH, Anthropic VP ≠ VNP) -/
theorem mul_pow_pos {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {c x : R} (hc : 0 < c)
    (hx : 0 < x) (n : ℕ) : 0 < c * x ^ n := mul_pos hc (pow_pos hx n)

/-- (A5: 2 statements, found 4 times in Anthropic ETH) -/
theorem pow_pos_of_pos_of_le {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {a x : R} (ha : 0 < a)
    (h : a ≤ x) (n : ℕ) : 0 < x ^ n := pow_pos (ha.trans_le h) n

/-- (A4: `two_pow_mul_nonneg`) -/
theorem pow_mul_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ a ^ n * b := mul_nonneg (pow_nonneg ha n) hb

/-- (Tau Ceti: a step of `birkhoff_cross_ratio_le`, there for `n = 2` in `ℝ`) -/
theorem pow_sub_one_nonneg {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R] {a : R} (ha : 1 ≤ a) (n : ℕ) : 0 ≤ a ^ n - 1 :=
  sub_nonneg.2 (one_le_pow₀ ha)

end Paclib
