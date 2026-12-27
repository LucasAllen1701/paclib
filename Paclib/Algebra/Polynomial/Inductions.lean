/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.Polynomial.Inductions`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem Polynomial.eq_C_coeff_zero_add_X_mul_divX {R : Type*} [Semiring R] (p : Polynomial R) :
    p = Polynomial.C (p.coeff 0) + Polynomial.X * p.divX := by
  rw [add_comm, Polynomial.X_mul_divX_add]

end Paclib
