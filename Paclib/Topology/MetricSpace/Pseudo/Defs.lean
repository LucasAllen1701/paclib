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

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem summable_const : ∀ (ε' : ℝ), Summable fun n => ε' / 2 ^ (n + 1) := by
  intro ε'
  exact (summable_geometric_two' ε').congr (fun n => by ring)

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem tsum_one_div_three_pow : ∑' (j : ℕ), (1 / 3 : ℝ) ^ j = ((1 : ℝ) - (1 / 3 : ℝ))⁻¹ := by
  exact
  tsum_geometric_of_lt_one (by norm_num) (by norm_num)

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem summable_one : Summable fun j => (1 / 3 : ℝ) ^ j := by
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

end Paclib
