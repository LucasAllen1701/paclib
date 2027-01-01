import FactorTest

/-!
A second file for `run.py`, which imports the first. What it repeats is in both files, so the lemma goes into the first one.
-/

namespace FactorTest

/-! ## A step of this file and one of the other -/

theorem two_mul_le_of_sq_add_sq_le (u v w : ℤ) (h : u ^ 2 + v ^ 2 ≤ w) : 2 * (u * v) ≤ w + 0 := by
  have h0 : 2 * (u * v) ≤ u ^ 2 + v ^ 2 := by
    have h1 : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
    have h2 : (u - v) ^ 2 = u ^ 2 - 2 * (u * v) + v ^ 2 := by ring
    linarith
  linarith

/-! ## A step of this file that is a theorem of the other -/

theorem sq_le_of_sq_add_lt (x y z : ℤ) (hz : x ^ 2 + y ^ 2 < z) : x ^ 2 ≤ z := by
  have h1 : x ^ 2 ≤ x ^ 2 + y ^ 2 := by
    have h : 0 ≤ y ^ 2 := sq_nonneg y
    have h' : x ^ 2 + 0 ≤ x ^ 2 + y ^ 2 := by gcongr
    simpa using h'
  exact h1.trans hz.le

end FactorTest
