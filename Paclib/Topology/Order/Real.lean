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
  intro y y₀ hy _ h0 _ hy₀
  have h_eq_zero_of_nonpos (hle : ∀ n, y n ≤ 0) : y = 0 := funext fun n => nonpos_iff_eq_zero.1 (hle n)
  have h_eq_zero_of_eq_zero (e : y = 0) : y₀ = 0 := by subst e; exact tendsto_nhds_unique hy h0
  show ∃ n, 0 < y n
  by_contra! hle
  exact hy₀.ne' (h_eq_zero_of_eq_zero (h_eq_zero_of_nonpos hle))

end Paclib
