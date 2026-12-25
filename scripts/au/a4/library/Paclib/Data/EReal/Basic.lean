import Mathlib.Tactic

/-! Staged by the antiunifier (A4, scripts/au/a4/cross.py): shared lemmas whose statements mention only Mathlib and Lean. Not part of paclib until reviewed. -/

namespace Paclib

open IsClosed in
/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem pos_of_pos : ∀ (r : ℝ), r.toEReal > OfNat.ofNat 0 → OfNat.ofNat 0 < r := by
  intro r hε
  exact EReal.coe_pos.mp hε

end Paclib
