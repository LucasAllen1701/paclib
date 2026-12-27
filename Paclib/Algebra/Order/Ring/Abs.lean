/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.Order.Ring.Abs`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem abs_ite_one_zero_le {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] (p : Prop) [Decidable p] :
    |if p then (1 : R) else 0| ≤ 1 := by
  split_ifs <;> simp

end Paclib
