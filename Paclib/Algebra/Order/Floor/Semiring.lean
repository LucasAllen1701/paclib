/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Order.Floor.Semiring`

## Found by the antiunifier

The lemmas marked "A4" are general forms of statements that repeat in Tao's measure theory companion
(`docs/A4.md`, `docs/exact-rule.md`).
-/

namespace Paclib

/-- (A4: `two_mul_floor_le_floor_two_mul`) -/
theorem Nat.mul_floor_le_floor_natCast_mul {R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [FloorSemiring R]
    (n : ℕ) {a : R} (ha : 0 ≤ a) : n * ⌊a⌋₊ ≤ ⌊n * a⌋₊ :=
  Nat.le_floor (by push_cast; exact mul_le_mul_of_nonneg_left (Nat.floor_le ha) n.cast_nonneg)

/-- (A4: `floor_two_mul_lt_two_mul_floor_add_two`, `natCast_floor_two_mul_lt`) -/
theorem Nat.floor_natCast_mul_lt_mul_floor_add {R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [FloorSemiring R]
    {n : ℕ} (hn : n ≠ 0) {a : R} (ha : 0 ≤ a) : ⌊n * a⌋₊ < n * ⌊a⌋₊ + n := by
  have h_lt_natCast : n * a < (n * ⌊a⌋₊ + n : ℕ) := by
    rw [← Nat.mul_add_one]
    push_cast
    exact mul_lt_mul_of_pos_left (Nat.lt_floor_add_one a) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  show ⌊n * a⌋₊ < n * ⌊a⌋₊ + n
  exact (Nat.floor_lt (mul_nonneg n.cast_nonneg ha)).2 h_lt_natCast

end Paclib
