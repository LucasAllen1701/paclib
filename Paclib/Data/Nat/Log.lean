/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2025 Sorrachai Yingchareonthawornhcai.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Data.Nat.Log`.

## From the VP ≠ VNP and ETH projects

The lemmas marked "A5" generalize statements that repeat in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0. `docs/A5-library.md` says how they were chosen.

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (crypto-notes: `Complexity.two_pow_mul_log_le`) -/
theorem Nat.two_pow_mul_log_two_le_pow_add (a t : ℕ) : 2 ^ (a * Nat.log 2 t) ≤ t ^ a + a := by
  have h_two_pow_mul_log_two_le_pow_add (ht : 0 < t) : 2 ^ (a * Nat.log 2 t) ≤ t ^ a + a := by
    rw [mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 ht.ne') a).trans (Nat.le_add_right _ _)
  have h_two_pow_mul_log_two_zero_le : 2 ^ (a * Nat.log 2 0) ≤ 0 ^ a + a := by
    cases a <;> simp
  show 2 ^ (a * Nat.log 2 t) ≤ t ^ a + a
  rcases t.eq_zero_or_pos with rfl | ht
  · exact h_two_pow_mul_log_two_zero_le
  · exact h_two_pow_mul_log_two_le_pow_add ht

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.clog_two (n : ℕ) : Nat.clog 2 n = (n - 1).size := by
  have h_le_two_pow_size_sub_one : n ≤ 2 ^ (n - 1).size := Nat.le_of_pred_lt (n - 1).lt_size_self
  have h_two_pow_clog_two_pos : 0 < 2 ^ Nat.clog 2 n := Nat.two_pow_pos _
  have h_le_two_pow_clog_two : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
  have h_sub_one_lt_two_pow_clog_two : n - 1 < 2 ^ Nat.clog 2 n := by omega
  show Nat.clog 2 n = (n - 1).size
  exact le_antisymm (Nat.clog_le_of_le_pow h_le_two_pow_size_sub_one) (Nat.size_le.2 h_sub_one_lt_two_pow_clog_two)

/-- (A5: found 2 times in OpenAI SAT) -/
theorem Nat.clog_two_of_one_lt {n : ℕ} (h : 1 < n) : Nat.clog 2 n = (n - 1).log2 + 1 := by
  have h_log2_sub_one : (n - 1).log2 = Nat.log 2 (n - 1) := Nat.log2_eq_log_two
  have h2 : n ≤ 2 ^ (Nat.log 2 (n - 1) + 1) := Nat.le_of_pred_lt (Nat.lt_pow_succ_log_self one_lt_two (n - 1))
  have h_two_pow_log_two_sub_one_lt : 2 ^ Nat.log 2 (n - 1) < n := (Nat.pow_log_le_self 2 (by omega)).trans_lt (by omega)
  show Nat.clog 2 n = (n - 1).log2 + 1
  exact h_log2_sub_one ▸ le_antisymm (Nat.clog_le_of_le_pow h2) ((Nat.lt_clog_iff_pow_lt one_lt_two).2 h_two_pow_log_two_sub_one_lt)

/-- (A5: found 3 times in Anthropic ETH, OpenAI SAT) -/
theorem Nat.clog_le (b n : ℕ) : Nat.clog b n ≤ n := by
  have h_clog_le_of_le_one (h : b ≤ 1) : Nat.clog b n ≤ n := by
    simp [Nat.clog_of_left_le_one h]
  have h_of_one_lt (h : 1 < b) : Nat.clog b n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_pow_self h).le
  show Nat.clog b n ≤ n
  rcases Nat.lt_or_ge 1 b with h | h
  · exact h_of_one_lt h
  · exact h_clog_le_of_le_one h

/-- Rounding up. (CSLib: `clog2_half_le`) -/
theorem Nat.clog_add_sub_one_div {b : ℕ} (hb : 1 < b) (n : ℕ) : Nat.clog b ((n + b - 1) / b) = Nat.clog b n - 1 := by
  have h_clog_of_one_lt (hn : 1 < n) : Nat.clog b ((n + b - 1) / b) = Nat.clog b n - 1 := by
    rw [Nat.clog_of_one_lt hb hn, Nat.add_sub_cancel]
  have h_clog_of_le_one (hn : n ≤ 1) : Nat.clog b ((n + b - 1) / b) = Nat.clog b n - 1 := by
    rw [Nat.clog_of_right_le_one hn, Nat.clog_of_right_le_one (Nat.div_le_of_le_mul (by omega))]
  show Nat.clog b ((n + b - 1) / b) = Nat.clog b n - 1
  rcases Nat.lt_or_ge 1 n with hn | hn
  · exact h_clog_of_one_lt hn
  · exact h_clog_of_le_one hn

/-- Rounding down. (CSLib: `clog2_floor_half_le`) -/
theorem Nat.clog_div_le_clog_sub_one {b : ℕ} (hb : 1 < b) (n : ℕ) : Nat.clog b (n / b) ≤ Nat.clog b n - 1 :=
  (Nat.clog_mono_right b (Nat.div_le_div_right (by omega))).trans_eq (Nat.clog_add_sub_one_div hb n)

/-- One more digit raises the logarithm by one.
(Tau Ceti: `Nat.log_mul_add`) -/
theorem Nat.log_mul_add {b n e : ℕ} (hb : 1 < b) (hn : n ≠ 0) (he : e < b) :
    Nat.log b (b * n + e) = Nat.log b n + 1 := by
  have h_le : b ≤ b * n + e :=
    (Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hn)).trans (Nat.le_add_right _ _)
  show Nat.log b (b * n + e) = Nat.log b n + 1
  rw [Nat.log_of_one_lt_of_le hb h_le, Nat.mul_add_div (by omega), Nat.div_eq_of_lt he]
  simp

end Paclib
