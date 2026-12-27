/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.Group.Fin.Basic`.
-/

namespace Paclib

/-- (A5: 2 statements, found 4 times in OpenAI VP ≠ VNP) -/
theorem Fin.ofNat_add_one {n : ℕ} [NeZero n] (k : ℕ) : Fin.ofNat n k + 1 = Fin.ofNat n (k + 1) := by
  ext
  simp [Fin.val_add]

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem Fin.sub_one_ne_left {n : ℕ} [NeZero n] (hn : 1 < n) (k : Fin n) : k - 1 ≠ k := by
  have h_one_ne_zero : (1 : Fin n) ≠ 0 := by simp [Fin.ext_iff, Nat.mod_eq_of_lt hn]
  show k - 1 ≠ k
  exact mt sub_eq_self.1 h_one_ne_zero

end Paclib
