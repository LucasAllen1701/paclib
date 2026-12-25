import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic

/-! Staged by the antiunifier (A4, scripts/au/a4/cross.py): shared lemmas whose statements mention only Mathlib and Lean. Not part of paclib until reviewed. -/

namespace Paclib

open ENNReal Filter in
/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem Filter.Tendsto.le : ∀ {y : ℕ → ENNReal} {y₀ : ENNReal}, Filter.Tendsto y Filter.atTop (nhds y₀) → Monotone y → ∀ (n : ℕ), y n ≤ y₀ := by
  intro x x₀ hx_lim hx
  exact hx.ge_of_tendsto hx_lim

open ENNReal Filter in
/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem exists_pos : ∀ {y : ℕ → ENNReal} {y₀ : ENNReal}, Filter.Tendsto y Filter.atTop (nhds y₀) → Monotone y → Filter.Tendsto (fun (n : ℕ) => (0 : ENNReal)) Filter.atTop (nhds (0 : ENNReal)) → (∀ (n : ℕ), y n ≤ y₀) → (0 : ENNReal) < y₀ → ∃ (n : ℕ), (0 : ENNReal) < y n := by
  intro x x₀ hx_lim hx zero_conv hx_lt hx₀
  by_contra!
  have hx0 : x = 0 := by ext n; exact nonpos_iff_eq_zero.mp (this n)
  subst hx0
  have := tendsto_nhds_unique hx_lim zero_conv
  order

end Paclib
