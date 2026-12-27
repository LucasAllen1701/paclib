/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.BigOperators.Intervals`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.two_mul_sum_Icc_one_id (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  have h_two_mul_sum_Icc_one_add_one_id : ∀ m, 2 * ∑ i ∈ Finset.Icc 1 m, i = m * (m + 1) → 2 * ∑ i ∈ Finset.Icc 1 (m + 1), i = (m + 1) * (m + 1 + 1) :=
    fun m h => by rw [Finset.sum_Icc_succ_top (by omega), mul_add, h]; ring
  show 2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1)
  exact Nat.rec rfl h_two_mul_sum_Icc_one_add_one_id n

end Paclib
