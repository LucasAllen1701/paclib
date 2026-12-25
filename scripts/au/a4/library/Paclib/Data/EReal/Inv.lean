import Mathlib.Tactic

/-! Staged by the antiunifier (A4, scripts/au/a4/cross.py): shared lemmas whose statements mention only Mathlib and Lean. Not part of paclib until reviewed. -/

namespace Paclib

open IsClosed in
/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem div_two_pow_add_one_pos : ∀ (ε' : ℝ), OfNat.ofNat 0 < ε' → ∀ (n : ℕ), OfNat.ofNat 0 < ε'.toEReal / OfNat.ofNat 2 ^ (n + OfNat.ofNat 1) := by
  intro ε' hε'_pos
  exact fun n => by
    apply EReal.div_pos (EReal.coe_pos.mpr hε'_pos)
    · exact EReal.coe_pow 2 (n+1) ▸ EReal.coe_pos.mpr (by positivity)
    · exact EReal.coe_pow 2 (n+1) ▸ EReal.coe_ne_top ((2:ℝ)^(n+1))

end Paclib
