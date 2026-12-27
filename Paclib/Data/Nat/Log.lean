/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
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
-/

namespace Paclib

/-- (crypto-notes: `Complexity.two_pow_mul_log_le`) -/
theorem Nat.two_pow_mul_log_le (a t : ℕ) : 2 ^ (a * Nat.log 2 t) ≤ t ^ a + a := by
  have of_pos (ht : 0 < t) : 2 ^ (a * Nat.log 2 t) ≤ t ^ a + a := by
    rw [mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 ht.ne') a).trans (Nat.le_add_right _ _)
  show 2 ^ (a * Nat.log 2 t) ≤ t ^ a + a
  rcases t.eq_zero_or_pos with rfl | ht
  · cases a <;> simp
  · exact of_pos ht

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.clog_two_eq_size_sub_one (n : ℕ) : Nat.clog 2 n = (n - 1).size := by
  have h1 : n ≤ 2 ^ (n - 1).size := Nat.le_of_pred_lt (n - 1).lt_size_self
  have h2 : 0 < 2 ^ Nat.clog 2 n := Nat.two_pow_pos _
  have h3 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
  have h4 : n - 1 < 2 ^ Nat.clog 2 n := by omega
  show Nat.clog 2 n = (n - 1).size
  exact le_antisymm (Nat.clog_le_of_le_pow h1) (Nat.size_le.2 h4)

/-- (A5: found 2 times in OpenAI SAT) -/
theorem Nat.clog_two_eq_log2_sub_one_add_one {n : ℕ} (h : 1 < n) : Nat.clog 2 n = (n - 1).log2 + 1 := by
  have h1 : (n - 1).log2 = Nat.log 2 (n - 1) := Nat.log2_eq_log_two
  have h2 : n ≤ 2 ^ (Nat.log 2 (n - 1) + 1) := Nat.le_of_pred_lt (Nat.lt_pow_succ_log_self one_lt_two (n - 1))
  have h3 : 2 ^ Nat.log 2 (n - 1) < n := (Nat.pow_log_le_self 2 (by omega)).trans_lt (by omega)
  show Nat.clog 2 n = (n - 1).log2 + 1
  exact h1 ▸ le_antisymm (Nat.clog_le_of_le_pow h2) ((Nat.lt_clog_iff_pow_lt one_lt_two).2 h3)

/-- (A5: found 3 times in Anthropic ETH, OpenAI SAT) -/
theorem Nat.clog_le_self (b n : ℕ) : Nat.clog b n ≤ n := by
  rcases Nat.lt_or_ge 1 b with h | h
  · exact Nat.clog_le_of_le_pow (Nat.lt_pow_self h).le
  · simp [Nat.clog_of_left_le_one h]

end Paclib
