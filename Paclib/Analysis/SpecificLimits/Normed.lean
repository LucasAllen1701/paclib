/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Analysis.SpecificLimits.Normed`

## Found by the antiunifier

The lemmas marked "A4" are general forms of statements that repeat in Tao's measure theory companion
(`docs/A4.md`, `docs/exact-rule.md`).
-/

namespace Paclib

/-- (A4: `summable_const`) -/
theorem summable_div_pow {𝕜 : Type*} [NormedField 𝕜] (a : 𝕜) {r : 𝕜} (hr : 1 < ‖r‖) : Summable fun n : ℕ => a / r ^ n :=
  ((summable_geometric_of_norm_lt_one (norm_inv r ▸ inv_lt_one_of_one_lt₀ hr)).mul_left a).congr fun n => by
    rw [inv_pow, div_eq_mul_inv]

end Paclib
