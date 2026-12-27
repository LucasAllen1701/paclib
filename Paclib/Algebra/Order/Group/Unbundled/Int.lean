/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.Order.Group.Unbundled.Int`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Int.natCast_natAbs_lt {z a : ℤ} (h : |z| < a) : (z.natAbs : ℤ) < a := z.natCast_natAbs.trans_lt h

/-- (A5: 2 statements, found 4 times in Anthropic ETH) -/
theorem Int.natAbs_le_of_abs_le_natCast {z : ℤ} {n : ℕ} (h : |z| ≤ n) : z.natAbs ≤ n := Nat.cast_le.1 (z.natCast_natAbs.trans_le h)

end Paclib
