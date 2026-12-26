/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Tactic

/-!
# Shared lemmas found by the antiunifier

The antiunifier (A4, `docs/A4.md`) found each of these lemmas in more than one file of Tao's
measure theory companion, chapters 1.1 to 1.3, in the *Analysis I* repository
(`scripts/au/a4/files.txt`). Their statements mention only Mathlib and Lean, so each sits at the
path of the Mathlib file it can first follow (SPEC §9.1).

Each is kept because `exact?` cannot prove it from Mathlib alone (the exact? rule, SPEC §9.1).
The ones it can prove are listed with their Mathlib proofs in `docs/exact-rule.md`.
-/

namespace Paclib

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
theorem natCast_floor_two_mul_lt_two_mul_natCast_floor_add_two : ∀ {y : ℝ}, ↑⌊(2 : ℝ) * y⌋₊ ≤ (2 : ℝ) * y → y < ↑⌊y⌋₊ + (1 : ℝ) → y < ↑⌊y⌋₊ + (1 : ℝ) → ↑⌊(2 : ℝ) * y⌋₊ ≤ (2 : ℝ) * y → ↑⌊(2 : ℝ) * y⌋₊ < (2 : ℝ) * ↑⌊y⌋₊ + (2 : ℝ) := by
  intro z h3_1 this_1
  intro this h3
  linarith

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem natCast_floor_two_mul_le_two_mul : ∀ {y : ℝ}, 0 ≤ y → ↑⌊2 * y⌋₊ ≤ 2 * y := by
  intro z hz
  exact Nat.floor_le (mul_nonneg (by norm_num) hz)

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem two_mul_floor_le_floor_two_mul : ∀ {y : ℝ}, ↑⌊y⌋₊ ≤ y → ↑⌊y⌋₊ ≤ y → 2 * ⌊y⌋₊ ≤ ⌊2 * y⌋₊ := by
  intro z hfloor_1
  intro hfloor
  apply Nat.le_floor
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem floor_of_mem_Ico_zero_one : ∀ ⦃x₂ : ℝ⦄, x₂ ∈ Set.Ico 0 1 → ⌊x₂⌋₊ = 0 := by
  intro x₁ hx₁_Ico
  exact Nat.floor_eq_zero.mpr hx₁_Ico.2

end Paclib
