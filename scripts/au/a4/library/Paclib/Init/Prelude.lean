import Mathlib.Tactic

/-! Staged by the antiunifier (A4, scripts/au/a4/cross.py): shared lemmas whose statements mention only Mathlib and Lean. Not part of paclib until reviewed. -/

namespace Paclib

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem not_add_lt : ∀ {d₁ d₂ : ℕ} (j : Fin d₂), ¬↑j + d₁ < d₁ := by
  intro d₁ d₂ j
  exact Nat.not_lt.mpr (Nat.le_add_left d₁ _)

open Pointwise in
/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem val_lt_2 : ∀ {d₂ : ℕ} (j : Fin d₂), ↑j < d₂ := by
  intro d₁
  intro i
  exact i.isLt

end Paclib
