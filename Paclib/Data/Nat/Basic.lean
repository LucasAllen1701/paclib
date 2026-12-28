/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Nat.Basic`.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.mul_add_one_pos {k : ℕ} (hk : 0 < k) (n : ℕ) : 0 < k * (n + 1) := Nat.mul_pos hk n.succ_pos

/-- (A5: found 2 times in OpenAI VP ≠ VNP) -/
theorem Nat.add_mul_mod_eq_of_lt {a n : ℕ} (h : a < n) (b : ℕ) : (a + n * b) % n = a :=
  (Nat.add_mul_mod_self_left a n b).trans (Nat.mod_eq_of_lt h)

/-- (A5: 3 statements, found 7 times in Anthropic ETH, OpenAI VP ≠ VNP) -/
theorem Nat.add_mul_div_eq_of_lt {a n : ℕ} (h : a < n) (b : ℕ) : (a + n * b) / n = b := by
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt h), Nat.div_eq_of_lt h, zero_add]

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.sub_add_one_eq_of_sub_eq_add_one {l j k : ℕ} (h : l - j = k + 1) : l - (j + 1) = k := by omega

/-- (A5: 2 statements, found 4 times in Anthropic ETH) -/
theorem Nat.sub_add_one_eq_of_sub_add_one_eq {l j k : ℕ} (hj : j < l) (h : l - (j + 1) = k) : l - (k + 1) = j := by omega

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.sub_eq_sub_succ_add_one {l j : ℕ} (hj : j < l) : l - j = l - (j + 1) + 1 := by omega

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem Nat.lt_of_add_add_one_eq {j k n : ℕ} (h : j + (k + 1) = n) : j < n := by omega

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.sub_lt_of_pos_of_pos_of_le {a j k : ℕ} (ha : 0 < a) (hj : 0 < j) (h : j ≤ k) : j - a < k :=
  (Nat.sub_lt hj ha).trans_le h

/-- (A5: 5 statements, found 13 times in Anthropic ETH, OpenAI VP ≠ VNP) -/
theorem Nat.mul_add_lt_mul {x y a b : ℕ} (hx : x < a) (hy : y < b) : x * b + y < a * b :=
  (Nat.add_lt_add_left hy _).trans_le ((Nat.succ_mul x b).symm.trans_le (Nat.mul_le_mul_right b hx))

/-- (A5: found 3 times in Anthropic ETH, OpenAI VP ≠ VNP) -/
theorem Nat.eq_and_eq_of_mul_add_eq_mul_add {n x x' y y' : ℕ} (hy : y < n) (hy' : y' < n) (h : x * n + y = x' * n + y') :
    x = x' ∧ y = y' := by
  have h_add_mul : y + n * x = y' + n * x' := by linarith
  have h2 : x = x' := by rw [← Nat.add_mul_div_eq_of_lt hy x, h_add_mul, Nat.add_mul_div_eq_of_lt hy' x']
  have h3 : y = y' := by rw [← Nat.add_mul_mod_eq_of_lt hy x, h_add_mul, Nat.add_mul_mod_eq_of_lt hy' x']
  show x = x' ∧ y = y'
  exact ⟨h2, h3⟩

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.mod_four (n : ℕ) : n % 4 = (n.testBit 0).toNat + 2 * (n.testBit 1).toNat := by
  have h_toNat_testBit_zero : (n.testBit 0).toNat = n / 2 ^ 0 % 2 := Nat.toNat_testBit n 0
  have h_toNat_testBit_one : (n.testBit 1).toNat = n / 2 ^ 1 % 2 := Nat.toNat_testBit n 1
  show n % 4 = (n.testBit 0).toNat + 2 * (n.testBit 1).toNat
  omega

/-- (A5: 2 statements, found 6 times in Anthropic ETH) -/
theorem Nat.pos_of_pos_of_pow_le {m n k : ℕ} (hm : 0 < m) (h : m ^ k ≤ n) : 0 < n := (Nat.pow_pos hm).trans_le h

/-- (A5: found 3 times in Anthropic ETH) -/
theorem Nat.le_of_pow_le {m n k : ℕ} (hk : k ≠ 0) (h : m ^ k ≤ n) : m ≤ n := (Nat.le_self_pow hk m).trans h

/-- (A5: found 3 times in Anthropic ETH) -/
theorem Nat.le_mul_pow {c n : ℕ} (hc : c ≠ 0) (hn : n ≠ 0) (m : ℕ) : m ≤ c * m ^ n :=
  (Nat.le_self_pow hn m).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hc))

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.pow_le_mul {K k m d e : ℕ} (hK : 0 < K) (hk : 0 < k) (hde : d ≤ e) (h : K ^ e ≤ m) : K ^ d ≤ k * m :=
  ((Nat.pow_le_pow_right hK hde).trans h).trans (Nat.le_mul_of_pos_left m hk)

/-- A power `x ^ n` is at most `2 ^ (x * n)`, since `x ≤ 2 ^ x`.
(A5: 2 statements, found 4 times in Anthropic ETH; abc-lean: `Nat.pow_le_two_pow_mul`) -/
theorem Nat.pow_le_two_pow_mul (x n : ℕ) : x ^ n ≤ 2 ^ (x * n) :=
  (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n).trans_eq (pow_mul 2 x n).symm

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.mul_pow_mono {a b c d x : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (hx : 0 < x) : a * x ^ c ≤ b * x ^ d :=
  Nat.mul_le_mul hab (Nat.pow_le_pow_right hx hcd)

/-- Among any `q` consecutive numbers there is a multiple of `q`.
(Tau Ceti: `Nat.exists_dvd_between_of_pos`) -/
theorem Nat.exists_dvd_between_of_pos {q : ℕ} (hq : 0 < q) (M : ℕ) :
    ∃ m, q ∣ m ∧ M ≤ m ∧ m < M + q := by
  have h_mod_lt : (M + q - 1) % q < q := Nat.mod_lt (M + q - 1) hq
  have h_mod_add_div : (M + q - 1) % q + q * ((M + q - 1) / q) = M + q - 1 := Nat.mod_add_div (M + q - 1) q
  have h_le : M ≤ q * ((M + q - 1) / q) := by
    omega
  have h_mul_div_le : q * ((M + q - 1) / q) ≤ M + q - 1 := Nat.mul_div_le (M + q - 1) q
  have h_lt : q * ((M + q - 1) / q) < M + q := by
    omega
  show ∃ m, q ∣ m ∧ M ≤ m ∧ m < M + q
  refine ⟨q * ((M + q - 1) / q), ⟨_, rfl⟩, ?_, ?_⟩
  · exact h_le
  · exact h_lt

end Paclib
