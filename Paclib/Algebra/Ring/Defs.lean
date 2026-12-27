/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.Ring.Defs`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem mul_add_one_mul {R : Type*} [CommSemiring R] (a t b : R) : a * (t + 1) * b = t * (a * b) + a * b := by ring

/-- (A5: found 2 times in OpenAI SAT) -/
theorem eq_zero_of_eq_neg {R : Type*} [Ring R] [NoZeroDivisors R] (h2 : (2 : R) ≠ 0) {x : R} (h : x = -x) : x = 0 := by
  have h_two_mul : 2 * x = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.2 h
  show x = 0
  exact (mul_eq_zero.1 h_two_mul).resolve_left h2

end Paclib
