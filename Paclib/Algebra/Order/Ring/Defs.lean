/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.Order.Ring.Defs`.
-/

namespace Paclib

/-- (A5: 6 statements, found 13 times in Anthropic ETH, Anthropic VP ≠ VNP) -/
theorem mul_pow_pos {R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] {c x : R} (hc : 0 < c)
    (hx : 0 < x) (n : ℕ) : 0 < c * x ^ n := mul_pos hc (pow_pos hx n)

/-- (A5: 2 statements, found 4 times in Anthropic ETH) -/
theorem pow_pos_of_pos_of_le {R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] {a x : R} (ha : 0 < a)
    (h : a ≤ x) (n : ℕ) : 0 < x ^ n := pow_pos (ha.trans_le h) n

end Paclib
