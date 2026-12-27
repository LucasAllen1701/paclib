/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Finsupp.Multiset`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Multiset.toFinsupp_erase {α : Type*} [DecidableEq α] (s : Multiset α) (a : α) :
    Multiset.toFinsupp (s.erase a) = Multiset.toFinsupp s - Finsupp.single a 1 := by
  have h_count_erase : ∀ b, (s.erase a).count b = s.count b - Finsupp.single a 1 b := fun b => by
    rcases eq_or_ne b a with rfl | h <;> simp_all [Multiset.count_erase_of_ne, eq_comm]
  show Multiset.toFinsupp (s.erase a) = Multiset.toFinsupp s - Finsupp.single a 1
  exact Finsupp.ext h_count_erase

end Paclib
