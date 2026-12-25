import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic

/-! Staged by the antiunifier (A4, scripts/au/a4/cross.py): shared lemmas whose statements mention only Mathlib and Lean. Not part of paclib until reviewed. -/

namespace Paclib

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem lt_ofNat_two_pow_add : ∀ {k k' : ℕ} ⦃j : Fin (OfNat.ofNat 2 ^ (k + k'))⦄, j.val < OfNat.ofNat (OfNat.ofNat 2) ^ (k + k') := by
  intro k k' i
  exact i.isLt

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem testBit_eq_false : ∀ {k k' : ℕ} ⦃j : Fin (OfNat.ofNat 2 ^ (k + k'))⦄ (bit : ℕ), j.val < OfNat.ofNat (OfNat.ofNat 2) ^ (k + k') → k + k' ≤ bit → j.val.testBit bit = false := by
  intro k k' i
  intro bit hi_lt h
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi_lt (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h))

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem lt_ofNat_two_pow_add_ofNat_zero : ∀ {k : ℕ} ⦃j : Fin (OfNat.ofNat 2 ^ k)⦄, j.val < OfNat.ofNat (OfNat.ofNat 2) ^ (k + OfNat.ofNat (OfNat.ofNat 0)) := by
  intro k i
  simp only [add_zero]
  exact i.isLt

end Paclib
