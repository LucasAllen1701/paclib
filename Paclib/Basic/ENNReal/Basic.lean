/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Tactic

/-!
# Shared lemmas found by the antiunifier

The antiunifier (A4, `docs/A4.md`) found each of these lemmas in more than one file of Tao's
measure theory companion, chapters 1.1 to 1.3, in the *Analysis I* repository
(`scripts/au/a4/files.txt`). Their statements mention only Mathlib and Lean, so each sits at the
path of the Mathlib file it can first follow (SPEC §9.1).

Each is kept because `exact?` cannot prove it from Mathlib alone (the exact? rule, SPEC §9.1).
The ones it can prove are listed with their Mathlib proofs in `docs/exact-rule.md`.
-/

namespace Paclib

open ENNReal Filter in
/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem lt_top_imp_eq : ∀ {y₀ : ENNReal}, let y₀' := y₀.toNNReal; y₀ < ⊤ → y₀ = ↑y₀' := by
  intro x₀ x₀' hx₀'
  rw [coe_toNNReal]; order

end Paclib
