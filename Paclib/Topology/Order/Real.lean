/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Algebra.Order.Ring.Star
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
theorem exists_pos : ∀ {y : ℕ → ENNReal} {y₀ : ENNReal}, Filter.Tendsto y Filter.atTop (nhds y₀) → Monotone y → Filter.Tendsto (fun (n : ℕ) => (0 : ENNReal)) Filter.atTop (nhds (0 : ENNReal)) → (∀ (n : ℕ), y n ≤ y₀) → (0 : ENNReal) < y₀ → ∃ (n : ℕ), (0 : ENNReal) < y n := by
  intro x x₀ hx_lim hx zero_conv hx_lt hx₀
  by_contra!
  have hx0 : x = 0 := by ext n; exact nonpos_iff_eq_zero.mp (this n)
  subst hx0
  have := tendsto_nhds_unique hx_lim zero_conv
  order

end Paclib
