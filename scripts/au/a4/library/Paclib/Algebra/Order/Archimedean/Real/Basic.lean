import Mathlib.Tactic

/-! Staged by the antiunifier (A4, scripts/au/a4/cross.py): shared lemmas whose statements mention only Mathlib and Lean. Not part of paclib until reviewed. -/

namespace Paclib

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem floor_two_mul_ge_two_mul_floor : ∀ {y : ℝ}, 2 * ⌊y⌋₊ ≤ ⌊2 * y⌋₊ → ⌊2 * y⌋₊ ≥ 2 * ⌊y⌋₊ := by
  intro x h1_1
  exact h1_1

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem two_mul_lt_two_mul_natCast_floor_add_one : ∀ {y : ℝ}, y < ↑⌊y⌋₊ + 1 → y < ↑⌊y⌋₊ + 1 → 2 * y < 2 * (↑⌊y⌋₊ + 1) := by
  intro z this_1
  intro this
  linarith

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem floor_two_mul_lt_two_mul_floor_add_two : ∀ {y : ℝ}, (y < ↑⌊y⌋₊ + (1 : ℝ) → ↑⌊(2 : ℝ) * y⌋₊ ≤ (2 : ℝ) * y → ↑⌊(2 : ℝ) * y⌋₊ < (2 : ℝ) * ↑⌊y⌋₊ + (2 : ℝ)) → y < ↑⌊y⌋₊ + (1 : ℝ) → ↑⌊(2 : ℝ) * y⌋₊ ≤ (2 : ℝ) * y → ⌊(2 : ℝ) * y⌋₊ < (2 : ℕ) * ⌊y⌋₊ + (2 : ℕ) := by
  intro x h4_1
  intro this h3
  exact_mod_cast (h4_1 this h3)

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem lt_natCast_floor_add_one : ∀ {y : ℝ}, y < ↑⌊y⌋₊ + 1 := by
  intro z
  exact Nat.lt_floor_add_one z

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem natCast_floor_two_mul_lt_two_mul_natCast_floor_add_two : ∀ {y : ℝ}, ↑⌊(2 : ℝ) * y⌋₊ ≤ (2 : ℝ) * y → y < ↑⌊y⌋₊ + (1 : ℝ) → y < ↑⌊y⌋₊ + (1 : ℝ) → ↑⌊(2 : ℝ) * y⌋₊ ≤ (2 : ℝ) * y → ↑⌊(2 : ℝ) * y⌋₊ < (2 : ℝ) * ↑⌊y⌋₊ + (2 : ℝ) := by
  intro z h3_1 this_1
  intro this h3
  linarith

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem natCast_floor_two_mul_le_two_mul : ∀ {y : ℝ}, 0 ≤ y → ↑⌊2 * y⌋₊ ≤ 2 * y := by
  intro z hz
  exact Nat.floor_le (mul_nonneg (by norm_num) hz)

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem floor_two_mul : ∀ {z : ℝ}, ⌊2 * z⌋₊ = 2 * (⌊2 * z⌋₊ / 2) + ⌊2 * z⌋₊ % 2 := by
  intro z
  exact (Nat.div_add_mod _ _).symm

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem two_mul_floor_le_floor_two_mul : ∀ {y : ℝ}, ↑⌊y⌋₊ ≤ y → ↑⌊y⌋₊ ≤ y → 2 * ⌊y⌋₊ ≤ ⌊2 * y⌋₊ := by
  intro z hfloor_1
  intro hfloor
  apply Nat.le_floor
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem floor_two_mul_lt_two_mul_floor_add_two_of_floor_two_mul_lt_two_mul_floor_add_two_of_lt_natCast_floor_add_one : ∀ {y : ℝ}, (y < ↑⌊y⌋₊ + 1 → ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2) → y < ↑⌊y⌋₊ + 1 → ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2 := by
  intro x s_1 this_1
  exact (s_1 this_1)

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem floor_two_mul_lt_two_mul_floor_add_two_of_natCast_floor_two_mul_le_two_mul_of_floor_two_mul_lt_two_mul_floor_add_two_of_lt_natCast_floor_add_one : ∀ {y : ℝ}, ↑⌊2 * y⌋₊ ≤ 2 * y → (y < ↑⌊y⌋₊ + 1 → ↑⌊2 * y⌋₊ ≤ 2 * y → ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2) → y < ↑⌊y⌋₊ + 1 → ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2 := by
  intro x h3_1 s
  intro this
  exact (s this h3_1)

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem two_mul_floor_le : ∀ {y : ℝ}, ↑⌊y⌋₊ ≤ y → (↑⌊y⌋₊ ≤ y → 2 * ⌊y⌋₊ ≤ ⌊2 * y⌋₊) → 2 * ⌊y⌋₊ ≤ ⌊2 * y⌋₊ := by
  intro z hfloor_1 s
  exact (s hfloor_1)

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem floor_of_mem_Ico_zero_one : ∀ ⦃x₂ : ℝ⦄, x₂ ∈ Set.Ico 0 1 → ⌊x₂⌋₊ = 0 := by
  intro x₁ hx₁_Ico
  exact Nat.floor_eq_zero.mpr hx₁_Ico.2

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem natCast_floor_le : ∀ {y : ℝ}, 0 ≤ y → ↑⌊y⌋₊ ≤ y := by
  intro z hz
  exact Nat.floor_le hz

end Paclib
