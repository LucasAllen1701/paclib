/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.BigOperators.Group.Finset.Basic`.
-/

namespace Paclib

/-- (A5: found 2 times in OpenAI SAT) -/
theorem List.sum_map_eq_sum_univ {α M : Type*} [Fintype α] [AddCommMonoid M] {l : List α} (h : ∀ a, a ∈ l) (hl : l.Nodup)
    (f : α → M) : (l.map f).sum = ∑ a, f a := by
  classical
  rw [← List.sum_toFinset f hl]
  congr 1
  ext; simp [h]

end Paclib
