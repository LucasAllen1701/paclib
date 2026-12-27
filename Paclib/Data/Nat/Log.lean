/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Data.Nat.Log`.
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

end Paclib
