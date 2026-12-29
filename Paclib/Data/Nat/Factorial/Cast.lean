/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Nat.Factorial.Cast`.
-/

namespace Paclib

/-- (A5: 3 statements, found 13 times in Anthropic ETH) -/
theorem Nat.natCast_factorial_ne_zero {R : Type*} [AddMonoidWithOne R] [CharZero R] (n : ℕ) : (n.factorial : R) ≠ 0 :=
  Nat.cast_ne_zero.2 n.factorial_ne_zero

/-- (A5: found 3 times in Anthropic ETH) -/
theorem Nat.natCast_factorial_pos {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] (n : ℕ) :
    (0 : R) < n.factorial := Nat.cast_pos.2 n.factorial_pos

end Paclib
