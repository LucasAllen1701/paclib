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

## From the crypto-notes library

The lemmas marked "crypto-notes" are adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit
a9d52cd), which is dual licensed, MIT or CC0. `docs/crypto-notes.md` says how they were chosen.
-/

namespace Paclib

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem testBit_eq_false : ∀ {k k' : ℕ} ⦃j : Fin (OfNat.ofNat 2 ^ (k + k'))⦄ (bit : ℕ), j.val < OfNat.ofNat (OfNat.ofNat 2) ^ (k + k') → k + k' ≤ bit → j.val.testBit bit = false := by
  intro k k' i
  intro bit hi_lt h
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi_lt (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h))

/-- (crypto-notes: `Complexity.pow_le_pow_mul`) -/
theorem Nat.pow_le_pow_mul {t u k : ℕ} (h : t ≤ u ^ k) (a : ℕ) : t ^ a ≤ u ^ (k * a) :=
  pow_mul u k a ▸ Nat.pow_le_pow_left h a

/-- (crypto-notes: `Complexity.add_two_pow_le`) -/
theorem Nat.add_two_pow_le (n c : ℕ) : (n + 2) ^ c ≤ 3 ^ c * n ^ c + 3 ^ c := by
  rcases n.eq_zero_or_pos with rfl | pos
  · exact (Nat.pow_le_pow_left (by decide) c).trans (Nat.le_add_left ..)
  · exact ((Nat.pow_le_pow_left (by omega) c).trans_eq (Nat.mul_pow 3 n c)).trans (Nat.le_add_right ..)

end Paclib
