/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Basic.ENNReal.Inv`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open scoped _root_.ENNReal

/-- (Tau Ceti: a step of `exists_inv_eq_of_inv_lt_inv_add`, there for `b ≠ ∞`) -/
theorem ENNReal.inv_toReal_le_inv_toReal {a b : ℝ≥0∞} (ha : a ≠ 0) (hab : a ≤ b) : b.toReal⁻¹ ≤ a.toReal⁻¹ := by
  rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv]
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.2 ha) (ENNReal.inv_le_inv.2 hab)

/-- (Tau Ceti: a step of `exists_inv_eq_of_inv_lt_inv_add`, there for `a ≠ ∞`) -/
theorem ENNReal.inv_toReal_le_one {a : ℝ≥0∞} (ha : 1 ≤ a) : a.toReal⁻¹ ≤ 1 := by
  simpa using ENNReal.inv_toReal_le_inv_toReal one_ne_zero ha

/-- (Tau Ceti: `inv_eq_ofReal_of_inv_eq`, there for `x + y = 1` and inverses) -/
theorem ENNReal.ofReal_mul_add_ofReal_mul {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal x * a + ENNReal.ofReal y * b = ENNReal.ofReal (x * a.toReal + y * b.toReal) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hx, ENNReal.ofReal_mul hy, ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb]

/-- If `s⁻¹` is at most a sub-convex combination of `a⁻¹` and `b⁻¹`, then `s` is at least the smaller of `a` and `b`.
(Tau Ceti: `one_le_of_inv_eq`, there for `c = 1` and `x + y = 1`) -/
theorem ENNReal.le_of_inv_le_add {a b c s x y : ℝ≥0∞} (hxy : x + y ≤ 1) (ha : c ≤ a) (hb : c ≤ b) (hs : s⁻¹ ≤ x * a⁻¹ + y * b⁻¹) : c ≤ s := by
  have h_le : s⁻¹ ≤ c⁻¹ :=
    calc s⁻¹ ≤ x * a⁻¹ + y * b⁻¹ := hs
      _ ≤ x * c⁻¹ + y * c⁻¹ := by gcongr
      _ = (x + y) * c⁻¹ := (add_mul _ _ _).symm
      _ ≤ 1 * c⁻¹ := by gcongr
      _ = c⁻¹ := one_mul _
  show c ≤ s
  exact ENNReal.inv_le_inv.1 h_le

end Paclib
