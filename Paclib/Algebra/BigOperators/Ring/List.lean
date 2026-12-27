/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.BigOperators.Ring.List`.
-/

namespace Paclib

/-- (A5: found 3 times in OpenAI SAT) -/
theorem List.sum_map_div {ι K : Type*} [DivisionSemiring K] (l : List ι) (f : ι → K) (d : K) :
    (l.map fun i => f i / d).sum = (l.map f).sum / d := by
  simp only [div_eq_mul_inv, List.sum_map_mul_right]

end Paclib
