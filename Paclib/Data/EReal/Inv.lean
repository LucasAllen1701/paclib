/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.EReal.Inv`

## Found by the antiunifier

The lemmas marked "A4" are general forms of statements that repeat in Tao's measure theory companion
(`docs/A4.md`, `docs/exact-rule.md`).
-/

namespace Paclib

/-- (A4: `div_two_pow_add_one_pos`) -/
theorem EReal.div_pow_pos {a b : EReal} (ha : 0 < a) (hb : 0 < b) (hb' : b ≠ ⊤) (n : ℕ) : 0 < a / b ^ n := by
  lift b to ℝ using ⟨hb', (EReal.bot_lt_zero.trans hb).ne'⟩
  rw [← EReal.coe_pow]
  exact EReal.div_pos ha (EReal.coe_pos.2 (pow_pos (EReal.coe_pos.1 hb) n)) (EReal.coe_ne_top _)

end Paclib
