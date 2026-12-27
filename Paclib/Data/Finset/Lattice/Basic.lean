/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Finset.Lattice.Basic`.
-/

namespace Paclib

/-- (A5: 2 statements, found 4 times in OpenAI SAT) -/
theorem Finset.notMem_union_of_notMem_of_notMem {α : Type*} [DecidableEq α] {a : α} {s t : Finset α} (hs : a ∉ s) (ht : a ∉ t) :
    a ∉ s ∪ t :=
  Finset.notMem_union.2 ⟨hs, ht⟩

end Paclib
