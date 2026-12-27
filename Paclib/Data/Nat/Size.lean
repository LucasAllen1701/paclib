/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Nat.Size`.
-/

namespace Paclib

/-- (A5: 2 statements, found 11 times in Anthropic ETH) -/
theorem Nat.size_le_self (n : ℕ) : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

/-- (A5: found 2 times in Anthropic ETH, OpenAI SAT) -/
theorem Nat.length_bits_le (n : ℕ) : n.bits.length ≤ n := n.size_eq_bits_len.trans_le (Nat.size_le_self n)

/-- (A5: 2 statements, found 6 times in Anthropic ETH, Anthropic VP ≠ VNP) -/
theorem Nat.size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size :=
  Nat.size_le.2 ((Nat.mul_lt_mul'' a.lt_size_self b.lt_size_self).trans_eq (pow_add 2 _ _).symm)

/-- (A5: found 3 times in Anthropic ETH) -/
theorem Nat.size_le_mul_size {n b e : ℕ} (h : n < b ^ e) : n.size ≤ e * b.size := by
  have h_pow_le_two_pow_mul_size : b ^ e ≤ 2 ^ (e * b.size) := (Nat.pow_le_pow_left b.lt_size_self.le e).trans_eq (by rw [mul_comm, pow_mul])
  show n.size ≤ e * b.size
  exact Nat.size_le.2 (h.trans_le h_pow_le_two_pow_mul_size)

/-- (A5: found 3 times in Anthropic ETH) -/
theorem Nat.pow_le_two_pow_mul_size (b e : ℕ) : b ^ e ≤ 2 ^ (e * b.size) :=
  (Nat.pow_le_pow_left b.lt_size_self.le e).trans_eq (by rw [mul_comm, pow_mul])

/-- (A5: found 2 times in OpenAI SAT) -/
theorem Nat.size_pow_le_mul_size {e : ℕ} (he : e ≠ 0) (b : ℕ) : (b ^ e).size ≤ e * b.size :=
  Nat.size_le.2 ((Nat.pow_lt_pow_left b.lt_size_self he).trans_eq (by rw [mul_comm, pow_mul]))

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.size_two_pow_mul_le (k a : ℕ) : (2 ^ k * a).size ≤ a.size + k :=
  Nat.size_le.2 ((Nat.mul_lt_mul_of_pos_left a.lt_size_self (Nat.two_pow_pos k)).trans_eq (by rw [mul_comm, pow_add]))

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.two_pow_size_sub_one_le {n : ℕ} (hn : n ≠ 0) : 2 ^ (n.size - 1) ≤ n :=
  Nat.lt_size.1 (Nat.sub_one_lt (Nat.size_pos.2 (Nat.pos_of_ne_zero hn)).ne')

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.two_pow_size_le_two_mul {n : ℕ} (hn : n ≠ 0) : 2 ^ n.size ≤ 2 * n := by
  have h_size_sub_one_add_one : n.size - 1 + 1 = n.size := Nat.sub_add_cancel (Nat.size_pos.2 (Nat.pos_of_ne_zero hn))
  have h_two_pow_size : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by rw [← pow_succ', h_size_sub_one_add_one]
  show 2 ^ n.size ≤ 2 * n
  exact h_two_pow_size.trans_le (Nat.mul_le_mul_left 2 (Nat.two_pow_size_sub_one_le hn))

/-- (A5: 2 statements, found 5 times in Anthropic ETH) -/
theorem Nat.size_le_two_mul_sqrt_add_two (n : ℕ) : n.size ≤ 2 * n.sqrt + 2 := by
  have h_lt_sq_sqrt_add_one : n < (n.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have h_sq_sqrt_add_one_le : (n.sqrt + 1) ^ 2 ≤ 2 ^ (2 * n.sqrt + 2) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self 2).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
  show n.size ≤ 2 * n.sqrt + 2
  exact Nat.size_le.2 (h_lt_sq_sqrt_add_one.trans_le h_sq_sqrt_add_one_le)

end Paclib
