/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2026 Samuel Schlesinger.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Analysis.SpecificLimits.Normed`

## Found by the antiunifier

The lemmas marked "A4" are general forms of statements that repeat in Tao's measure theory companion
(`docs/A4.md`, `docs/exact-rule.md`).

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (A4: `summable_const`) -/
theorem summable_div_pow {𝕜 : Type*} [NormedDivisionRing 𝕜] (a : 𝕜) {r : 𝕜} (hr : 1 < ‖r‖) : Summable fun n : ℕ => a / r ^ n :=
  ((summable_geometric_of_norm_lt_one (norm_inv r ▸ inv_lt_one_of_one_lt₀ hr)).mul_left a).congr fun n => by
    rw [inv_pow, div_eq_mul_inv]

open _root_.Filter in
/-- (CSLib: `eventually_mul_pow_le_pow`) -/
theorem Nat.eventually_mul_pow_le_pow (c k : ℕ) {b : ℕ} (hb : 1 < b) : ∀ᶠ n : ℕ in atTop, c * n ^ k ≤ b ^ n := by
  have h_isLittleO := Asymptotics.isLittleO_iff_nat_mul_le.1
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k (r := b) (by exact_mod_cast hb)) c
  show ∀ᶠ n : ℕ in atTop, c * n ^ k ≤ b ^ n
  exact h_isLittleO.mono fun n hn => by exact_mod_cast (by simpa using hn : (c : ℝ) * n ^ k ≤ (b : ℝ) ^ n)

open _root_.Filter in
/-- (CSLib: `eventually_add_one_le_pow_div`) -/
theorem Nat.eventually_add_one_le_pow_div {b : ℕ} (hb : 1 < b) : ∀ᶠ n : ℕ in atTop, n + 1 ≤ b ^ n / n := by
  have h_two_mul_sq_le := Nat.eventually_mul_pow_le_pow 2 2 hb
  show ∀ᶠ n : ℕ in atTop, n + 1 ≤ b ^ n / n
  filter_upwards [h_two_mul_sq_le, eventually_ge_atTop 1] with n hn hn0
  exact (Nat.le_div_iff_mul_le hn0).2 (by nlinarith)

open _root_.Filter in
/-- (CSLib: `eventually_mul_log_le`) -/
theorem Nat.eventually_mul_log_le (c : ℕ) {b : ℕ} (hb : 1 < b) : ∀ᶠ n : ℕ in atTop, c * Nat.log b n ≤ n := by
  have h_mul_le_pow : ∀ᶠ m : ℕ in atTop, c * m ≤ b ^ m := by simpa using Nat.eventually_mul_pow_le_pow c 1 hb
  have h_tendsto_log : Tendsto (Nat.log b) atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop (b ^ m)).mono fun _ => Nat.le_log_of_pow_le hb
  show ∀ᶠ n : ℕ in atTop, c * Nat.log b n ≤ n
  filter_upwards [h_tendsto_log.eventually h_mul_le_pow, eventually_ne_atTop 0] with n hn hn0
  exact hn.trans (Nat.pow_log_le_self b hn0)

end Paclib
