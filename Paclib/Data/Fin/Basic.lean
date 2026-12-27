/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Fin.Basic`.
-/

namespace Paclib

/-- (A5: found 4 times in OpenAI SAT) -/
theorem Fin.ne_of_le_of_lt {n c : ℕ} {i j : Fin n} (hi : c ≤ i) (hj : (j : ℕ) < c) : i ≠ j :=
  fun h => (hj.trans_le hi).ne (congrArg Fin.val h).symm

/-- (A5: 2 statements, found 4 times in OpenAI SAT) -/
theorem Fin.not_exists_castAdd_eq_of_le {m n : ℕ} {i : Fin (n + m)} (h : n ≤ i) : ¬∃ j, Fin.castAdd m j = i :=
  fun ⟨j, hj⟩ => (hj ▸ h : n ≤ (Fin.castAdd m j : ℕ)).not_gt j.isLt

end Paclib
