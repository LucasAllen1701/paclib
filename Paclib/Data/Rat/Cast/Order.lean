/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Rat.Cast.Order`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Rat.le_of_ratCast_lt_min_ratCast {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a : K} {p q : ℚ}
    (h : (p : K) < min a q) : p ≤ q :=
  Rat.cast_le.1 (lt_min_iff.1 h).2.le

/-- (A5: found 2 times in OpenAI SAT) -/
theorem Rat.natCast_natAbs_num_div_natCast_den {K : Type*} [DivisionRing K] {q : ℚ} (hq : 0 ≤ q) : (q.num.natAbs : K) / q.den = q := by
  have h_natCast_natAbs_num : (q.num.natAbs : K) = q.num := by rw [Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.2 hq)]
  show (q.num.natAbs : K) / q.den = q
  rw [h_natCast_natAbs_num, ← Rat.cast_def]

end Paclib
