import Mathlib.Tactic

/-! Staged by the antiunifier (A4, scripts/au/a4/cross.py): shared lemmas whose statements mention only Mathlib and Lean. Not part of paclib until reviewed. -/

namespace Paclib

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem summable_const : ∀ (ε' : ℝ), Summable fun n => ε' / 2 ^ (n + 1) := by
  intro ε'
  exact (summable_geometric_two' ε').congr (fun n => by ring)

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem tsum_one_div_three_pow : ∑' (j : ℕ), (1 / 3 : ℝ) ^ j = ((1 : ℝ) - (1 / 3 : ℝ))⁻¹ := by
  exact
  tsum_geometric_of_lt_one (by norm_num) (by norm_num)

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem summable_one : Summable fun j => (1 / 3 : ℝ) ^ j := by
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

end Paclib
