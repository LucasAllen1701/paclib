/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Group.Nat.Defs`

## Found by the antiunifier

The lemmas marked "A4" are general forms of statements that repeat in Tao's measure theory companion
(`docs/A4.md`, `docs/exact-rule.md`).

## From the crypto-notes library

The lemmas marked "crypto-notes" are adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit
a9d52cd), which is dual licensed, MIT or CC0. `docs/crypto-notes.md` says how they were chosen.
-/

namespace Paclib

/-- (A4: `testBit_eq_false`) -/
theorem Nat.testBit_eq_false {n i j : ℕ} (h : n < 2 ^ i) (hij : i ≤ j) : n.testBit j = false :=
  Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos hij))

/-- (crypto-notes: `Complexity.pow_le_pow_mul`) -/
theorem Nat.pow_le_pow_mul {t u k : ℕ} (h : t ≤ u ^ k) (a : ℕ) : t ^ a ≤ u ^ (k * a) :=
  pow_mul u k a ▸ Nat.pow_le_pow_left h a

/-- (crypto-notes: `Complexity.add_two_pow_le`) -/
theorem Nat.add_two_pow_le (n c : ℕ) : (n + 2) ^ c ≤ 3 ^ c * n ^ c + 3 ^ c := by
  have h_of_eq_zero : (0 + 2) ^ c ≤ 3 ^ c * 0 ^ c + 3 ^ c := (Nat.pow_le_pow_left (by decide) c).trans (Nat.le_add_left ..)
  have h_of_pos (pos : 0 < n) : (n + 2) ^ c ≤ 3 ^ c * n ^ c + 3 ^ c :=
    ((Nat.pow_le_pow_left (by omega) c).trans_eq (Nat.mul_pow 3 n c)).trans (Nat.le_add_right ..)
  show (n + 2) ^ c ≤ 3 ^ c * n ^ c + 3 ^ c
  rcases n.eq_zero_or_pos with rfl | pos
  · exact h_of_eq_zero
  · exact h_of_pos pos

end Paclib
