/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.GroupTheory.Perm.Fin`.
-/

namespace Paclib

/-- (A5: found 2 times in OpenAI VP ≠ VNP) -/
theorem Fin.finRotate_ne_self {n : ℕ} (hn : 1 < n) (j : Fin n) : finRotate n j ≠ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  show finRotate (m + 2) j ≠ j
  exact Equiv.Perm.mem_support.1 (support_finRotate.symm ▸ Finset.mem_univ j)

end Paclib
