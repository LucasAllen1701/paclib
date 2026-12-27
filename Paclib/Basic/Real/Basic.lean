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

## From the crypto-notes library

The lemmas marked "crypto-notes" are adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit
a9d52cd), which is dual licensed, MIT or CC0. `docs/crypto-notes.md` says how they were chosen.
-/

namespace Paclib

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem false_of_eq_of_le_and_lt : ∀ {b₁ a₂ b₂ : ℝ}, b₁ = b₂ → a₂ ≤ b₁ ∧ b₁ < b₂ → False := by
  intro b₁ a₂ b₂
  intro hb this
  linarith

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem two_zpow_pos : ∀ {n : ℤ}, (0 : ℝ) < (2 : ℝ) ^ n := by
  intro n
  exact zpow_pos (by norm_num) n

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem lt_sub_imp_eq_sub_sub_div_two_imp_pos : ∀ {t : ℝ} (a b : ℝ), let δ := (b - a - t) / 2; t < b - a → δ = (b - a - t) / 2 → 0 < δ := by
  intro t a b δ h_t_lt hδ_def
  linarith

/-- Found by the antiunifier (A4: the same statement up to renaming, in 2 files). -/
theorem zero_lt : ∀ (n : ℕ), (0 : ℝ) < (2 : ℝ) ^ n := by
  intro n
  positivity

open IsClosed in
/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem div_two_pow_add_one_nonneg : ∀ (ε' : ℝ), 0 < ε' → ∀ (n : ℕ), 0 ≤ ε' / 2 ^ (n + 1) := by
  intro ε' hε'_pos
  exact fun n => by positivity

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem two_pow_add_one_pos : ∀ (k : ℕ), (0 : ℝ) < (2 : ℝ) ^ (k + (1 : ℕ)) := by
  intro k
  positivity

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem mem_Ico_zero_one_of_lt_one_of_mem_Icc_zero_one : ∀ ⦃y : ℝ⦄, y < 1 → y ∈ Set.Icc 0 1 → y ∈ Set.Ico 0 1 := by
  intro x hx_lt_one hx
  exact ⟨hx.1, hx_lt_one⟩

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem two_pow_add_one_mul : ∀ {x : ℝ} (k : ℕ), 2 ^ (k + 1) * x = 2 * (2 ^ k * x) := by
  intro x k
  ring

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem two_pow_mul_nonneg : ∀ {y : ℝ}, y ∈ Set.Ico 0 1 → ∀ (n : ℕ), 0 ≤ 2 ^ n * y := by
  intro x hx
  intro n
  exact mul_nonneg (by positivity) hx.1

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem two_pow_mul_nonneg_of_mem_Ico_zero_one : ∀ {x : ℝ} (k : ℕ), x ∈ Set.Ico 0 1 → 0 ≤ 2 ^ k * x := by
  intro x k hx
  exact mul_nonneg (by positivity) hx.1

open EReal in
/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem neg_nonneg_of_neg : ∀ c < (0 : ℝ), (0 : ℝ) ≤ -c := by
  intro c hc
  exact neg_nonneg.mpr (le_of_lt hc)

section

open Finset

/-- (crypto-notes: `two_le_cast_card`) -/
theorem two_le_cast_card (K : Type*) [Field K] [Fintype K] : (2 : ℝ) ≤ Fintype.card K := by
  exact_mod_cast Fintype.one_lt_card (α := K)

end

section

open _root_.Real Filter

/-- (crypto-notes: `Cryptography.one_div_natCast_le`) -/
theorem one_div_natCast_le {S T : ℕ} (hS : 0 < S) (h : S ≤ T) : (1 / T : ℝ) ≤ 1 / S := by gcongr

end

section

open Finset

/-- (crypto-notes: `Fintype.sum_sq_sub_const`) -/
theorem Fintype.sum_sq_sub_const {V : Type*} [Fintype V] (x : V → ℝ) (m : ℝ) :
    ∑ v, (x v - m) ^ 2 = ∑ v, x v ^ 2 - 2 * (∑ v, x v) * m + Fintype.card V * m ^ 2 := by
  simp [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]

end

section

open _root_.Real Filter

/-- (crypto-notes: `Law.hoeffding_exponent`) -/
theorem Real.hoeffding_exponent (t c : ℝ) : t ^ 2 / (2 * (c / 4)) = 2 * t ^ 2 / c := by ring

/-- (crypto-notes: `Law.hoeffding_exponent_mul`) -/
theorem Real.hoeffding_exponent_mul (n ε c : ℝ) : 2 * (n * ε) ^ 2 / (n * c) = 2 * n * ε ^ 2 / c := by
  field_simp

end

end Paclib
