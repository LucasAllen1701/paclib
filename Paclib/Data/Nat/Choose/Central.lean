/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Choose.Central`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Nat in
/-- An upper bound for the central binomial coefficient, of the right order.
(Tau Ceti: `Nat.centralBinom_mul_sqrt_le_four_pow`) -/
theorem Nat.centralBinom_mul_sqrt_le_four_pow (n : ℕ) :
    (n.centralBinom : ℝ) * √(2 * n + 1) ≤ 4 ^ n := by
  have hsq : (n.centralBinom : ℝ) ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hrec : (n + 1 : ℝ) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
        exact_mod_cast succ_mul_centralBinom_succ n
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (n + 1 : ℝ) ^ 2)
      push_cast
      rw [_root_.pow_succ 16]
      nlinarith [mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 16 * (n + 1 : ℝ) ^ 2),
        sq_nonneg (n.centralBinom : ℝ), congrArg (· ^ 2) hrec]
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    pow_right_comm]
  norm_num [hsq]

open _root_.Nat in
/-- An upper bound for the middle binomial coefficient, of the right order.
(Tau Ceti: `Nat.choose_middle_mul_sqrt_le_two_pow`) -/
theorem Nat.choose_middle_mul_sqrt_le_two_pow (k : ℕ) :
    (k.choose (k / 2) : ℝ) * √(k + 1) ≤ 2 ^ k := by
  obtain ⟨n, rfl | rfl⟩ := k.even_or_odd'
  · convert centralBinom_mul_sqrt_le_four_pow n using 1 <;> norm_num [centralBinom, pow_mul]
  · have hchoose : (centralBinom (n + 1) : ℝ) = 2 * (2 * n + 1).choose n := by
      rw [centralBinom, mul_add_one, choose_succ_succ', choose_symm_half]
      push_cast
      ring
    have hsqrt : √((2 * n + 1 : ℝ) + 1) ≤ √(2 * (n + 1) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hdiv : (2 * n + 1) / 2 = n := by omega
    have h := centralBinom_mul_sqrt_le_four_pow (n + 1)
    rw [hchoose, _root_.pow_succ', mul_assoc] at h
    rw [hdiv, _root_.pow_succ, _root_.pow_mul]
    norm_num at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left hsqrt (cast_nonneg ((2 * n + 1).choose n))]

end Paclib
