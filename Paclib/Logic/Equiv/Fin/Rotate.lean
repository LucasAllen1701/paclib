/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Logic.Equiv.Fin.Rotate`.
-/

namespace Paclib

/-- (A5: found 2 times in OpenAI VP ≠ VNP) -/
theorem Fin.coe_finRotate_symm_zero {n : ℕ} [NeZero n] : ((finRotate n).symm 0 : ℕ) = n - 1 := by
  have h_finRotate_add_one_symm_zero (m : ℕ) : (finRotate (m + 1)).symm 0 = Fin.last m := (Equiv.symm_apply_eq _).2 finRotate_last.symm
  show ((finRotate n).symm 0 : ℕ) = n - 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact congrArg Fin.val (h_finRotate_add_one_symm_zero m)

end Paclib
