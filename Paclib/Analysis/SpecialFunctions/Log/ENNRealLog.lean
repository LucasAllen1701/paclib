/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `log_pow_div`, there for natural numbers) -/
theorem ENNReal.log_pow_div_natCast {n : ℕ} (hn : n ≠ 0) (x : ENNReal) : ENNReal.log (x ^ n) / n = ENNReal.log x := by
  rw [ENNReal.log_pow, ← EReal.mul_div]
  exact EReal.mul_div_cancel (EReal.natCast_ne_bot n) (EReal.natCast_ne_top n) (by exact_mod_cast hn)

end Paclib
