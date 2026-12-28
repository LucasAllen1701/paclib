/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Choose.Cast`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Nat in
/-- The step from one binomial coefficient to the next in its row, in any ring.
(Tau Ceti: `Nat.cast_choose_mul_sub`) -/
theorem Nat.cast_choose_mul_sub {R : Type*} [Ring R] (n k : ℕ) :
    (n.choose k : R) * ((n : R) - k) = ((k : R) + 1) * (n.choose (k + 1) : R) := by
  have h_of_le (h : k ≤ n) : (n.choose k : R) * ((n : R) - k) = ((k : R) + 1) * (n.choose (k + 1) : R) := by
    rw [← cast_sub h, ← cast_mul, ← choose_succ_right_eq, cast_mul,
      cast_succ]
    exact (cast_commute _ _).eq
  have h_of_lt (h : n < k) : (n.choose k : R) * ((n : R) - k) = ((k : R) + 1) * (n.choose (k + 1) : R) := by
    simp [choose_eq_zero_of_lt h, choose_eq_zero_of_lt (h.trans (lt_succ_self k))]
  show (n.choose k : R) * ((n : R) - k) = ((k : R) + 1) * (n.choose (k + 1) : R)
  rcases le_or_gt k n with h | h
  · exact h_of_le h
  · exact h_of_lt h

open _root_.Nat in
/-- The product of two inverse factorials, with a binomial coefficient.
(Tau Ceti: `Nat.inv_factorial_mul_inv_factorial`) -/
theorem Nat.inv_factorial_mul_inv_factorial {K : Type*} [DivisionSemiring K] [CharZero K] (m n : ℕ) :
    (m.factorial : K)⁻¹ * (n.factorial : K)⁻¹ =
      (choose (m + n) m : K) * ((m + n).factorial : K)⁻¹ := by
  rw [cast_add_choose K, div_eq_mul_inv,
    (cast_commute (m + n).factorial _).eq,
    mul_inv_cancel_right₀ (cast_ne_zero.mpr (factorial_ne_zero _)), ← mul_inv_rev]
  exact congrArg Inv.inv (cast_commute n.factorial (m.factorial : K)).eq

open _root_.Nat in
/-- The ratio of two neighbouring binomial coefficients on a diagonal.
(Tau Ceti: `Nat.cast_choose_add_one_div_cast_choose`) -/
theorem Nat.cast_choose_add_one_div_cast_choose {K : Type*} [DivisionSemiring K] [CharZero K] {n k : ℕ} (hk : k ≤ n) :
    ((n + 1).choose (k + 1) : K) / (n.choose k : K) = ((n : K) + 1) / ((k : K) + 1) := by
  rw [(cast_commute _ _).div_eq_div_iff (cast_ne_zero.mpr (choose_ne_zero hk))
    (cast_add_one_ne_zero k)]
  exact_mod_cast (add_one_mul_choose_eq n k).symm

end Paclib
