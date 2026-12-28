/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2026 Lean FRO, LLC.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorial.Basic
import Paclib.Data.Nat.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Nat.Factorial.Basic`.

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.factorial_le_two_pow_mul_self (n : ℕ) : n.factorial ≤ 2 ^ (n * n) :=
  n.factorial_le_pow.trans (Nat.pow_le_two_pow_mul n n)

/-- (CSLib: `clog_factorial_le_mul_clog`, there from the bounds on merge sort) -/
theorem Nat.clog_factorial_le_mul_clog {b : ℕ} (hb : 1 < b) (n : ℕ) : Nat.clog b n.factorial ≤ n * Nat.clog b n := by
  have h_factorial_le : n.factorial ≤ b ^ (n * Nat.clog b n) :=
    (Nat.factorial_le_pow n).trans ((Nat.pow_le_pow_left (Nat.le_pow_clog hb n) n).trans_eq (by rw [← pow_mul, mul_comm]))
  show Nat.clog b n.factorial ≤ n * Nat.clog b n
  exact Nat.clog_le_of_le_pow h_factorial_le

open _root_.Nat in
/-- A square as a falling factorial.
(Tau Ceti: `Nat.sq_eq_descFactorial_two_add`) -/
theorem Nat.sq_eq_descFactorial_two_add (n : ℕ) : n ^ 2 = n.descFactorial 2 + n := by
  have h_zero : 0 ^ 2 = (0 : ℕ).descFactorial 2 + 0 := by
    simp
  have h_succ : ∀ (n : ℕ), (n + 1) ^ 2 = (n + 1).descFactorial 2 + (n + 1) := by
    intro n
    rw [succ_descFactorial_succ, descFactorial_one, Nat.pow_two, succ_mul, Nat.mul_comm]
  show n ^ 2 = n.descFactorial 2 + n
  rcases n with _ | n
  · exact h_zero
  · exact h_succ n

end Paclib
