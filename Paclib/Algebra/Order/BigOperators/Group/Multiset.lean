/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.Order.BigOperators.Group.Multiset`.
-/

namespace Paclib

/-- (A5: found 24 times in Anthropic ETH) -/
theorem Multiset.sum_sub_add_cancel {M : Type*} [AddCommMonoid M] [DecidableEq M] {s t : Multiset M} (h : s ≤ t) :
    (t - s + s).sum = t.sum :=
  congrArg Multiset.sum (tsub_add_cancel_of_le h)

/-- (A5: found 3 times in Anthropic ETH) -/
theorem Multiset.sum_erase_le {M : Type*} [AddCommMonoid M] [PartialOrder M] [CanonicallyOrderedAdd M]
    [DecidableEq M] (s : Multiset M) (a : M) : (s.erase a).sum ≤ s.sum := by
  by_cases h : a ∈ s
  · exact le_add_self.trans_eq (Multiset.sum_erase h)
  · exact (congrArg Multiset.sum (Multiset.erase_of_notMem h)).le

end Paclib
