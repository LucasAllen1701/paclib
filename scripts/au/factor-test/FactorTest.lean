import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Ring.Abs

/-!
Examples for `scripts/au/factor.py` (docs/factor.md), which `run.py` in this folder checks.
-/

namespace FactorTest

/-! ## The same statement twice, in two proofs with other names -/

theorem sum_sq_pos (a b : ℤ) (ha : a ≠ 0) : 0 < a ^ 2 + b ^ 2 + 1 := by
  have h : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
    have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
    have h2 : (a - b) ^ 2 = a ^ 2 - 2 * (a * b) + b ^ 2 := by ring
    linarith
  have h' : 0 < a ^ 2 := by positivity
  nlinarith [sq_nonneg b]

theorem two_mul_le (x y z : ℤ) (hz : 2 * (x * y) ≤ z → 0 ≤ z) (h : x ^ 2 + y ^ 2 ≤ z) : 0 ≤ z := by
  have key : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by
    have h1 : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
    have h2 : (x - y) ^ 2 = x ^ 2 - 2 * (x * y) + y ^ 2 := by ring
    linarith
  exact hz (key.trans h)

/-! ## Two statements that differ in a number -/

theorem two_dvd_sq {n : ℕ} (h : 2 ∣ n ^ 2) : 4 ∣ n ^ 2 := by
  have h1 : 2 ∣ n := Nat.prime_two.dvd_of_dvd_pow h
  have h2 : 2 ^ 2 ∣ n ^ 2 := pow_dvd_pow_of_dvd h1 2
  exact (by norm_num : 4 = 2 ^ 2) ▸ h2

theorem dvd_mul_self_two {n m : ℕ} (h : 2 ∣ n ^ 2) : 2 ∣ n * m := by
  have h1 : 2 ∣ n := Nat.prime_two.dvd_of_dvd_pow h
  exact Dvd.dvd.mul_right h1 m

theorem dvd_mul_self_three {n m : ℕ} (h : 3 ∣ n ^ 2) : 3 ∣ n * m := by
  have h1 : 3 ∣ n := Nat.prime_three.dvd_of_dvd_pow h
  exact Dvd.dvd.mul_right h1 m

/-! ## Two steps of one proof that are cases of one lemma -/

theorem abs_bounds (a b c d : ℤ) (hab : |a| ≤ b) (hcd : |c + a| ≤ d) : a * 1 + (c + a) * 1 ≤ b + d := by
  have h1 : a * 1 ≤ b := by
    have h3 : a ≤ |a| := le_abs_self a
    have h4 : a * 1 = a := mul_one a
    linarith
  have h2 : (c + a) * 1 ≤ d := by
    have h3 : c + a ≤ |c + a| := le_abs_self (c + a)
    have h4 : (c + a) * 1 = c + a := mul_one (c + a)
    linarith
  linarith

/-! ## A step that is a theorem which is there already -/

theorem sq_le_sq_add (a b : ℤ) : a ^ 2 ≤ a ^ 2 + b ^ 2 := by
  have h : 0 ≤ b ^ 2 := sq_nonneg b
  have h' : a ^ 2 + 0 ≤ a ^ 2 + b ^ 2 := by gcongr
  simpa using h'

theorem sq_le_of_sq_add_le (x y z : ℤ) (hz : x ^ 2 + y ^ 2 ≤ z) : x ^ 2 ≤ z := by
  have h1 : x ^ 2 ≤ x ^ 2 + y ^ 2 := by
    have h : 0 ≤ y ^ 2 := sq_nonneg y
    have h' : x ^ 2 + 0 ≤ x ^ 2 + y ^ 2 := by gcongr
    simpa using h'
  exact h1.trans hz

end FactorTest
