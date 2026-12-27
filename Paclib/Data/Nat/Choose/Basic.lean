/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Nat.Choose.Basic`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.cast_choose_mul_factorial_mul_factorial {R : Type*} [Semiring R] {i j n : ℕ} (h : i + j = n) :
    (n.choose i : R) * i.factorial * j.factorial = n.factorial := by
  subst h
  rw [Nat.choose_symm_add]
  exact_mod_cast congrArg (Nat.cast (R := R)) (Nat.add_choose_mul_factorial_mul_factorial i j)

end Paclib
