/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.PNat.Basic`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem PNat.natCast_sub_one (n : ℕ+) : ((n : ℕ) : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := (Nat.cast_pred n.pos).symm

end Paclib
