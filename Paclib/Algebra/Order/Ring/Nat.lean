/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Order.Ring.Nat`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Nat in
/-- A power `x ^ k` is at most `2 ^ (x * k)`, since `x ≤ 2 ^ x`. (abc-lean:
`Nat.pow_le_two_pow_mul`) -/
theorem Nat.pow_le_two_pow_mul (x k : ℕ) :
    x ^ k ≤ 2 ^ (x * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k

/-- The `k`-th power of `n + 1` is at most `k ^ k` times `2 ^ n`. (abc-lean:
`Nat.add_one_pow_le_pow_self_mul_two_pow`) -/
theorem Nat.add_one_pow_le_pow_self_mul_two_pow (n k : ℕ) :
    (n + 1) ^ k ≤ k ^ k * 2 ^ n := by
  have h_add_one_pow_zero_le : (n + 1) ^ 0 ≤ 0 ^ 0 * 2 ^ n := by
    simpa using Nat.one_le_two_pow
  show (n + 1) ^ k ≤ k ^ k * 2 ^ n
  obtain rfl | pos := k.eq_zero_or_pos
  · exact h_add_one_pow_zero_le
  calc (n + 1) ^ k ≤ (k * (n / k + 1)) ^ k := Nat.pow_le_pow_left (Nat.lt_mul_div_succ n pos) k
    _ ≤ (k * 2 ^ (n / k)) ^ k := by
      gcongr
      exact Nat.lt_two_pow_self
    _ = k ^ k * 2 ^ (n / k * k) := by ring
    _ ≤ k ^ k * 2 ^ n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (n.div_mul_le_self k))

/-- The bound `n ^ 2 ≤ 2 ^ (n + 1)` is the case `k = 2` of the last one. (abc-lean:
`Nat.sq_le_two_pow_succ`) -/
theorem Nat.sq_le_two_pow_add_one :
    ∀ n : ℕ, n ^ 2 ≤ 2 ^ (n + 1)
  | 0 => by simp
  | n + 1 => (Paclib.Nat.add_one_pow_le_pow_self_mul_two_pow n 2).trans_eq (by ring)

end Paclib
