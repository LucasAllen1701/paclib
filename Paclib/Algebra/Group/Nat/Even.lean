/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.Group.Nat.Even`.
-/

namespace Paclib

/-- (A5: found 3 times in Anthropic VP ≠ VNP) -/
theorem Nat.two_mul_mul_sub_one_div_two (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.two_mul_div_two_of_even n.even_mul_pred_self

end Paclib
