import Mathlib.Tactic

/-! Staged by the antiunifier (A4, scripts/au/a4/cross.py): shared lemmas whose statements mention only Mathlib and Lean. Not part of paclib until reviewed. -/

namespace Paclib

open ENNReal Filter in
/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem lt_top_imp_eq : ∀ {y₀ : ENNReal}, let y₀' := y₀.toNNReal; y₀ < ⊤ → y₀ = ↑y₀' := by
  intro x₀ x₀' hx₀'
  rw [coe_toNNReal]; order

end Paclib
