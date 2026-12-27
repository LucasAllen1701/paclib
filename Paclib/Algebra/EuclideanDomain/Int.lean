/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.EuclideanDomain.Int`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Int.ediv_natCast_eq_ite (a : ℤ) (b : ℕ) :
    a / b = if 0 ≤ a then ((a.toNat / b : ℕ) : ℤ) else if b = 0 then 0 else -(((a.natAbs - 1) / b + 1 : ℕ) : ℤ) := by
  have h_negSucc_div_natCast : ∀ n c : ℕ, 0 < c → Int.negSucc n / (c : ℤ) = -(((n / c + 1 : ℕ)) : ℤ) := fun n c hc =>
    Int.negSucc_ediv n (Int.natCast_pos.2 hc)
  show a / b = if 0 ≤ a then ((a.toNat / b : ℕ) : ℤ) else if b = 0 then 0 else -(((a.natAbs - 1) / b + 1 : ℕ) : ℤ)
  rcases a with a | a <;> rcases b.eq_zero_or_pos with rfl | hb <;> simp_all [Nat.pos_iff_ne_zero]

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Int.emod_natCast_eq_ite (a : ℤ) (b : ℕ) :
    a % b = if 0 ≤ a then ((a.toNat % b : ℕ) : ℤ) else if b = 0 then a else ((b - 1 - (a.natAbs - 1) % b : ℕ) : ℤ) := by
  have h_negSucc_mod_natCast : ∀ n c : ℕ, 0 < c → n % c < c → Int.negSucc n % (c : ℤ) = ((c - 1 - n % c : ℕ) : ℤ) := fun n c hc h =>
    (Int.negSucc_emod n (Int.natCast_pos.2 hc)).trans (by omega)
  have h_negSucc_mod : ∀ n c : ℕ, 0 < c → Int.negSucc n % (c : ℤ) = ((c - 1 - n % c : ℕ) : ℤ) := fun n c hc => h_negSucc_mod_natCast n c hc (Nat.mod_lt n hc)
  show a % b = if 0 ≤ a then ((a.toNat % b : ℕ) : ℤ) else if b = 0 then a else ((b - 1 - (a.natAbs - 1) % b : ℕ) : ℤ)
  rcases a with a | a <;> rcases b.eq_zero_or_pos with rfl | hb <;> simp_all [Nat.pos_iff_ne_zero]

end Paclib
