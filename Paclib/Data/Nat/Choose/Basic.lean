/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Nat.Choose.Basic`.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.cast_choose_mul_factorial_mul_factorial {R : Type*} [NonAssocSemiring R] {i j n : ℕ} (h : i + j = n) :
    (n.choose i : R) * i.factorial * j.factorial = n.factorial := by
  subst h
  rw [Nat.choose_symm_add]
  exact_mod_cast congrArg (Nat.cast (R := R)) (Nat.add_choose_mul_factorial_mul_factorial i j)

open _root_.Nat in
/-- The pairs in a union of two sets: those inside each, and those across.
(Tau Ceti: `Nat.add_choose_two`) -/
theorem Nat.add_choose_two (m n : ℕ) : (m + n).choose 2 = m.choose 2 + n.choose 2 + m * n := by
  have h_zero : (m + 0).choose 2 = m.choose 2 + (0 : ℕ).choose 2 + m * 0 := by
    simp
  have h_choose_add_add_one_two (n : ℕ) : (m + (n + 1)).choose 2 = (m + n).choose 1 + (m + n).choose 2 := by
    rw [← add_assoc]
    exact choose_succ_succ (m + n) 1
  have h_choose_add_one_two (n : ℕ) : (n + 1).choose 2 = n.choose 1 + n.choose 2 := choose_succ_succ n 1
  have h_succ :
      ∀ (n : ℕ), (m + n).choose 2 = m.choose 2 + n.choose 2 + m * n →
        (m + (n + 1)).choose 2 = m.choose 2 + (n + 1).choose 2 + m * (n + 1) := by
    intro n ih
    rw [h_choose_add_add_one_two n, h_choose_add_one_two n, ih, choose_one_right, choose_one_right]
    ring
  show (m + n).choose 2 = m.choose 2 + n.choose 2 + m * n
  induction n with
  | zero => exact h_zero
  | succ n ih => exact h_succ n ih

open _root_.Nat _root_.Finset in
/-- The parity of `m.choose 2` is that of `m / 2`.
(Tau Ceti: `Nat.even_choose_two_iff`) -/
theorem Nat.even_choose_two_iff (m : ℕ) : Even (m.choose 2) ↔ Even (m / 2) := by
  have h_zero : Even ((0 : ℕ).choose 2) ↔ Even (0 / 2) := by
    decide
  have h_one : Even ((1 : ℕ).choose 2) ↔ Even (1 / 2) := by
    decide
  have h_choose_add_two_two (m : ℕ) : (m + 2).choose 2 = m.choose 2 + 2 * m + 1 := by
    rw [add_choose_two, choose_self]
    ring
  have h_add_two (m : ℕ) (ih : Even (m.choose 2) ↔ Even (m / 2)) : Even ((m + 2).choose 2) ↔ Even ((m + 2) / 2) := by
    rw [h_choose_add_two_two m, show (m + 2) / 2 = m / 2 + 1 by omega]
    simp [even_add_one, parity_simps, ih]
  show Even (m.choose 2) ↔ Even (m / 2)
  induction m using twoStepInduction with
  | zero => exact h_zero
  | one => exact h_one
  | more m ih _ => exact h_add_two m ih

open _root_.Nat _root_.Finset in
/-- The sign of the reversal of `m` elements.
(Tau Ceti: `Nat.neg_one_pow_choose_two`) -/
theorem Nat.neg_one_pow_choose_two {R : Type*} [Monoid R] [HasDistribNeg R] (m : ℕ) :
    (-1 : R) ^ m.choose 2 = (-1) ^ (m / 2) :=
  neg_one_pow_congr (even_choose_two_iff m)

open _root_.Nat in
/-- A falling factorial of the lower index lowers both indices of a binomial coefficient.
(Tau Ceti: `Nat.descFactorial_mul_choose`) -/
theorem Nat.descFactorial_mul_choose {m i : ℕ} (hmi : m ≤ i) (A : ℕ) :
    i.descFactorial m * A.choose i = A.descFactorial m * (A - m).choose (i - m) := by
  rw [descFactorial_eq_factorial_mul_choose, descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc, mul_comm (i.choose m) (A.choose i), choose_mul hmi]

open _root_.Nat in
/-- A rising factorial can be moved into `Nat.multichoose`.
(Tau Ceti: `Nat.add_ascFactorial_mul_multichoose`) -/
theorem Nat.ascFactorial_add_mul_multichoose (r m k : ℕ) :
    (r + k).ascFactorial m * r.multichoose k = r.ascFactorial m * (r + m).multichoose k := by
  apply Nat.eq_of_mul_eq_mul_left (factorial_pos k)
  calc k ! * ((r + k).ascFactorial m * r.multichoose k)
      = r.ascFactorial k * (r + k).ascFactorial m := by
        rw [ascFactorial_eq_factorial_mul_choose' r k, multichoose_eq]; ring
    _ = r.ascFactorial m * (r + m).ascFactorial k := by
      rw [ascFactorial_mul_ascFactorial, ascFactorial_mul_ascFactorial, add_comm k m]
    _ = k ! * (r.ascFactorial m * (r + m).multichoose k) := by
      rw [ascFactorial_eq_factorial_mul_choose' (r + m) k, multichoose_eq]; ring

end Paclib
