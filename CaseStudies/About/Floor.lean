/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Paclib.Algebra.Order.Floor.Semiring

/-!
# The example of ABOUT.md

`ABOUT.md` follows one theorem through paclib's tools. This file has the Lean of that example, so that CI checks it.

The three lemmas in `Original` are copied from the Lean companion to Terence Tao's *Analysis I*, with their proofs unchanged
(https://github.com/teorth/analysis, Apache 2.0, commit 554b68e, `Analysis/MeasureTheory/Section_1_3_2.lean`).
-/

namespace Paclib.About

namespace Original

/-- Helper: if ⌊2z⌋₊ % 2 = 1 then ⌊2z⌋₊ ≥ 2⌊z⌋₊ + 1 -/
lemma floor_two_mul_odd_ge {z : ℝ} (hz : 0 ≤ z) (hodd : ⌊2 * z⌋₊ % 2 = 1) :
    ⌊2 * z⌋₊ ≥ 2 * ⌊z⌋₊ + 1 := by
  have h_decomp : ⌊2 * z⌋₊ = 2 * (⌊2 * z⌋₊ / 2) + ⌊2 * z⌋₊ % 2 := (Nat.div_add_mod _ _).symm
  rw [hodd] at h_decomp
  have h_div : ⌊2 * z⌋₊ / 2 ≥ ⌊z⌋₊ := by
    have h1 : (2 * ⌊z⌋₊ : ℕ) ≤ ⌊2 * z⌋₊ := by
      have hfloor := Nat.floor_le hz
      apply Nat.le_floor
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    rw [mul_comm] at h1
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr h1
  omega

/-- Helper: if ⌊2z⌋₊ % 2 = 0 then ⌊2z⌋₊ ≤ 2⌊z⌋₊ -/
lemma floor_two_mul_even_le {z : ℝ} (hz : 0 ≤ z) (heven : ⌊2 * z⌋₊ % 2 = 0) :
    ⌊2 * z⌋₊ ≤ 2 * ⌊z⌋₊ := by
  have h_decomp : ⌊2 * z⌋₊ = 2 * (⌊2 * z⌋₊ / 2) + ⌊2 * z⌋₊ % 2 := (Nat.div_add_mod _ _).symm
  rw [heven, add_zero] at h_decomp
  have h_div : ⌊2 * z⌋₊ / 2 ≤ ⌊z⌋₊ := by
    have h1 : ⌊2 * z⌋₊ < 2 * (⌊z⌋₊ + 1) := by
      have := Nat.lt_floor_add_one z
      have h2 : 2 * z < 2 * (⌊z⌋₊ + 1) := by linarith
      have h3 : (⌊2 * z⌋₊ : ℝ) ≤ 2 * z := Nat.floor_le (mul_nonneg (by norm_num) hz)
      have h4 : (⌊2 * z⌋₊ : ℝ) < 2 * (↑⌊z⌋₊ + 1) := lt_of_le_of_lt h3 h2
      have h5 : (⌊2 * z⌋₊ : ℝ) < 2 * ⌊z⌋₊ + 2 := by linarith
      exact_mod_cast h5
    omega
  omega

/-- Helper: equal mod 2 and equal ⌊z⌋ implies equal ⌊2z⌋ -/
lemma floor_two_mul_eq_of_mod_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h_floor : ⌊x⌋₊ = ⌊y⌋₊) (h_mod : ⌊2 * x⌋₊ % 2 = ⌊2 * y⌋₊ % 2) :
    ⌊2 * x⌋₊ = ⌊2 * y⌋₊ := by
  by_cases hxodd : ⌊2 * x⌋₊ % 2 = 1
  · have hyodd := h_mod ▸ hxodd
    have hx_ge := floor_two_mul_odd_ge hx hxodd
    have hy_ge := floor_two_mul_odd_ge hy hyodd
    have hx_lt : ⌊2 * x⌋₊ < 2 * ⌊x⌋₊ + 2 := by
      have := Nat.lt_floor_add_one x
      have h2 : 2 * x < 2 * (⌊x⌋₊ + 1) := by linarith
      have h3 : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (mul_nonneg (by norm_num) hx)
      have h4 : (⌊2 * x⌋₊ : ℝ) < 2 * ⌊x⌋₊ + 2 := by linarith
      exact_mod_cast h4
    have hy_lt : ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2 := by
      have := Nat.lt_floor_add_one y
      have h2 : 2 * y < 2 * (⌊y⌋₊ + 1) := by linarith
      have h3 : (⌊2 * y⌋₊ : ℝ) ≤ 2 * y := Nat.floor_le (mul_nonneg (by norm_num) hy)
      have h4 : (⌊2 * y⌋₊ : ℝ) < 2 * ⌊y⌋₊ + 2 := by linarith
      exact_mod_cast h4
    omega
  · have hxeven : ⌊2 * x⌋₊ % 2 = 0 := Nat.mod_two_eq_zero_or_one (⌊2 * x⌋₊) |>.resolve_right hxodd
    have hyeven := h_mod ▸ hxeven
    have hx_le := floor_two_mul_even_le hx hxeven
    have hy_le := floor_two_mul_even_le hy hyeven
    have hx_ge : ⌊2 * x⌋₊ ≥ 2 * ⌊x⌋₊ := by
      have h1 : (2 * ⌊x⌋₊ : ℕ) ≤ ⌊2 * x⌋₊ := by
        have hfloor := Nat.floor_le hx
        apply Nat.le_floor
        simp only [Nat.cast_mul, Nat.cast_ofNat]
        linarith
      exact h1
    have hy_ge : ⌊2 * y⌋₊ ≥ 2 * ⌊y⌋₊ := by
      have h1 : (2 * ⌊y⌋₊ : ℕ) ≤ ⌊2 * y⌋₊ := by
        have hfloor := Nat.floor_le hy
        apply Nat.le_floor
        simp only [Nat.cast_mul, Nat.cast_ofNat]
        linarith
      exact h1
    omega

end Original

/-! ## With the two lemmas of paclib -/

/-- The third lemma above, with the same statement. The proof uses two general lemmas of paclib in place of the steps that were proved for `x` and again for `y`. -/
theorem floor_two_mul_eq_of_mod_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h_floor : ⌊x⌋₊ = ⌊y⌋₊) (h_mod : ⌊2 * x⌋₊ % 2 = ⌊2 * y⌋₊ % 2) :
    ⌊2 * x⌋₊ = ⌊2 * y⌋₊ := by
  have hx_le : 2 * ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := mod_cast Nat.mul_floor_le_floor_natCast_mul 2 hx
  have hy_le : 2 * ⌊y⌋₊ ≤ ⌊2 * y⌋₊ := mod_cast Nat.mul_floor_le_floor_natCast_mul 2 hy
  have hx_lt : ⌊2 * x⌋₊ < 2 * ⌊x⌋₊ + 2 := mod_cast Nat.floor_natCast_mul_lt_mul_floor_add two_ne_zero hx
  have hy_lt : ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2 := mod_cast Nat.floor_natCast_mul_lt_mul_floor_add two_ne_zero hy
  show ⌊2 * x⌋₊ = ⌊2 * y⌋₊
  omega

/-! ## The general theorem -/

/-- The same for any `n` in place of `2`, and any ordered semiring with a floor function in place of `ℝ`. -/
theorem floor_natCast_mul_eq_of_mod_eq {R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [FloorSemiring R]
    {n : ℕ} (hn : n ≠ 0) {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h_floor : ⌊x⌋₊ = ⌊y⌋₊) (h_mod : ⌊n * x⌋₊ % n = ⌊n * y⌋₊ % n) : ⌊n * x⌋₊ = ⌊n * y⌋₊ := by
  have h_div {z : R} (hz : 0 ≤ z) : ⌊n * z⌋₊ / n = ⌊z⌋₊ :=
    Nat.div_eq_of_lt_le (by rw [mul_comm]; exact Nat.mul_floor_le_floor_natCast_mul n hz)
      (by rw [mul_comm, Nat.mul_add_one]; exact Nat.floor_natCast_mul_lt_mul_floor_add hn hz)
  show ⌊n * x⌋₊ = ⌊n * y⌋₊
  rw [← Nat.div_add_mod ⌊n * x⌋₊ n, ← Nat.div_add_mod ⌊n * y⌋₊ n, h_div hx, h_div hy, h_floor, h_mod]

/-- The original is the case `n = 2` over `ℝ`. -/
example {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h_floor : ⌊x⌋₊ = ⌊y⌋₊) (h_mod : ⌊2 * x⌋₊ % 2 = ⌊2 * y⌋₊ % 2) :
    ⌊2 * x⌋₊ = ⌊2 * y⌋₊ :=
  mod_cast floor_natCast_mul_eq_of_mod_eq two_ne_zero hx hy h_floor (mod_cast h_mod)

end Paclib.About
