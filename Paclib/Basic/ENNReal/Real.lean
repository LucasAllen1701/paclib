/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Basic.ENNReal.Real`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.ENNReal in
/-- (Tau Ceti: `ENNReal.ofReal_posPart`) -/
theorem ENNReal.ofReal_posPart (x : ℝ) : ENNReal.ofReal (x⁺) = ENNReal.ofReal x := by
  have h_of_nonneg (hx : 0 ≤ x) : ENNReal.ofReal (x⁺) = ENNReal.ofReal x := by
    rw [posPart_eq_self.2 hx]
  have h_of_nonpos (hx : x ≤ 0) : ENNReal.ofReal (x⁺) = ENNReal.ofReal x := by
    rw [posPart_eq_zero.2 hx, ofReal_zero, ofReal_eq_zero.2 hx]
  show ENNReal.ofReal (x⁺) = ENNReal.ofReal x
  rcases le_total 0 x with hx | hx
  · exact h_of_nonneg hx
  · exact h_of_nonpos hx

open _root_.ENNReal in
/-- (Tau Ceti: `ofReal_sub_add_ofReal`) -/
theorem ENNReal.ofReal_sub_add_ofReal {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    ENNReal.ofReal (p - q) + ENNReal.ofReal q = ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_add (sub_nonneg.2 hqp) hq, sub_add_cancel]

end Paclib
