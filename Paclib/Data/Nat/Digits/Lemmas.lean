/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Nat.Digits.Lemmas`.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 2 times in OpenAI SAT) -/
theorem Nat.digits_two (n : ℕ) : Nat.digits 2 n = n.bits.map Bool.toNat := by
  rw [Nat.digits_two_eq_bits]
  exact List.map_congr_left fun b _ => by cases b <;> rfl

open _root_.Nat in
/-- The digit sum, by splitting off the last digit.
(Tau Ceti: `Nat.sum_digits_add_mul`) -/
theorem Nat.sum_digits_add_mul {b j : ℕ} (hj : j < b) (y : ℕ) :
    (digits b (j + b * y)).sum = j + (digits b y).sum := by
  have h_of_lt_one (hb : b < 1) : (digits b (j + b * y)).sum = j + (digits b y).sum := absurd (hj.trans hb) (by omega)
  have h_of_eq_one (hb : b = 1) : (digits b (j + b * y)).sum = j + (digits b y).sum := by
    subst hb
    simp [Nat.lt_one_iff.1 hj]
  have h_of_ne_zero (hb : 1 < b) (h : j ≠ 0 ∨ y ≠ 0) : (digits b (j + b * y)).sum = j + (digits b y).sum := by
    rw [digits_add b hb j y hj h, List.sum_cons]
  have h_eq_zero (h : ¬(j ≠ 0 ∨ y ≠ 0)) : j = 0 ∧ y = 0 := by
    simpa using h
  have h_of_eq_zero (h : ¬(j ≠ 0 ∨ y ≠ 0)) : (digits b (j + b * y)).sum = j + (digits b y).sum := by
    simp [h_eq_zero h]
  show (digits b (j + b * y)).sum = j + (digits b y).sum
  rcases lt_trichotomy b 1 with hb | hb | hb
  · exact h_of_lt_one hb
  · exact h_of_eq_one hb
  by_cases h : j ≠ 0 ∨ y ≠ 0
  · exact h_of_ne_zero hb h
  · exact h_of_eq_zero h

open _root_.Nat in
/-- A product over the digits, by splitting off the last digit.
(Tau Ceti: `Nat.prod_map_digits_add_mul`) -/
theorem Nat.prod_map_digits_add_mul {M : Type*} [Monoid M] {g : ℕ → M} (hg : g 0 = 1) {b j : ℕ}
    (hj : j < b) (y : ℕ) :
    ((digits b (j + b * y)).map g).prod = g j * ((digits b y).map g).prod := by
  have h_of_lt_one (hb : b < 1) : ((digits b (j + b * y)).map g).prod = g j * ((digits b y).map g).prod :=
    absurd (hj.trans hb) (by omega)
  have h_of_eq_one (hb : b = 1) : ((digits b (j + b * y)).map g).prod = g j * ((digits b y).map g).prod := by
    subst hb
    simp [Nat.lt_one_iff.1 hj, hg]
  have h_of_ne_zero (hb : 1 < b) (h : j ≠ 0 ∨ y ≠ 0) : ((digits b (j + b * y)).map g).prod = g j * ((digits b y).map g).prod := by
    rw [digits_add b hb j y hj h, List.map_cons, List.prod_cons]
  have h_eq_zero (h : ¬(j ≠ 0 ∨ y ≠ 0)) : j = 0 ∧ y = 0 := by
    simpa using h
  have h_of_eq_zero (h : ¬(j ≠ 0 ∨ y ≠ 0)) : ((digits b (j + b * y)).map g).prod = g j * ((digits b y).map g).prod := by
    simp [h_eq_zero h, hg]
  show ((digits b (j + b * y)).map g).prod = g j * ((digits b y).map g).prod
  rcases lt_trichotomy b 1 with hb | hb | hb
  · exact h_of_lt_one hb
  · exact h_of_eq_one hb
  by_cases h : j ≠ 0 ∨ y ≠ 0
  · exact h_of_ne_zero hb h
  · exact h_of_eq_zero h

open _root_.Nat in
/-- A prime does not divide the product of the factorials of the digits in its base.
(Tau Ceti: `Nat.Prime.not_dvd_prod_factorial_digits`) -/
theorem Nat.Prime.not_dvd_prod_factorial_map_digits {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬p ∣ ((digits p n).map factorial).prod := by
  rw [hp.prime.dvd_prod_iff]
  rintro ⟨_, hm, hdvd⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
  exact absurd (hp.dvd_factorial.1 hdvd) (not_le.2 (digits_lt_base hp.one_lt hd))

open _root_.Nat in
open _root_.Finset in
/-- Legendre's formula for the digit sum, with any range that is long enough.
(Tau Ceti: `Nat.sub_one_mul_sum_div_pow_succ_eq_sub_sum_digits`) -/
theorem Nat.sub_one_mul_sum_div_pow_succ_eq_sub_sum_digits {b f a : ℕ} (ha : a < b ^ f) :
    (b - 1) * ∑ i ∈ range f, a / b ^ (i + 1) = a - (digits b a).sum := by
  have h_zero : (b - 1) * ∑ i ∈ range f, 0 / b ^ (i + 1) = 0 - (digits b 0).sum := by
    simp
  have h_one_lt (ha0 : a ≠ 0) : 1 < b := lt_of_not_ge fun hb => ha0 (Nat.lt_one_iff.1 (ha.trans_le (pow_le_one₀ (Nat.zero_le b) hb)))
  have h_lt_pow (ha0 : a ≠ 0) (j : ℕ) (hj : (log b a).succ ≤ j) : a < b ^ (j + 1) :=
    (lt_pow_succ_log_self (h_one_lt ha0) a).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have h_div_eq_zero (ha0 : a ≠ 0) (j : ℕ) (hj : j ∉ range (log b a).succ) : a / b ^ (j + 1) = 0 :=
    div_eq_of_lt (h_lt_pow ha0 j (not_lt.1 (mt mem_range.2 hj)))
  have h_sum (ha0 : a ≠ 0) : ∑ i ∈ range f, a / b ^ (i + 1) = ∑ i ∈ range (log b a).succ, a / b ^ (i + 1) :=
    (sum_subset (range_subset_range.2 (log_lt_of_lt_pow ha0 ha)) fun j _ hj => h_div_eq_zero ha0 j hj).symm
  have h_of_ne_zero (ha0 : a ≠ 0) : (b - 1) * ∑ i ∈ range f, a / b ^ (i + 1) = a - (digits b a).sum := by
    rw [h_sum ha0]
    exact sub_one_mul_sum_log_div_pow_eq_sub_sum_digits a
  show (b - 1) * ∑ i ∈ range f, a / b ^ (i + 1) = a - (digits b a).sum
  rcases eq_or_ne a 0 with rfl | ha0
  · exact h_zero
  · exact h_of_ne_zero ha0

open _root_.Nat in
/-- Multiplying by `b ^ i` modulo `b ^ (i + k) - 1` rotates the digits.
(Tau Ceti: `Nat.pow_mul_mod_pow_add_sub_one`) -/
theorem Nat.pow_mul_mod_pow_add_sub_one {b i k a : ℕ} (ha : a < b ^ (i + k) - 1) :
    b ^ i * a % (b ^ (i + k) - 1) = a / b ^ k + b ^ i * (a % b ^ k) := by
  have h_mul_eq (u w A B : ℕ) (h : 1 ≤ u * w) : u * (w * A + B) = A + u * B + (u * w - 1) * A := by
    zify [h]
    ring
  have h_add_one_le (u A B : ℕ) (hA : A < u) : A + u * B + 1 ≤ u * (B + 1) := by
    rw [mul_add_one]
    omega
  have h_lt_of_lt (u w A B : ℕ) (hA : A < u) (hB : B + 1 < w) : A + u * B + 1 < u * w :=
    (h_add_one_le u A B hA).trans_lt (Nat.mul_lt_mul_of_pos_left hB (Nat.zero_lt_of_lt hA))
  have h_mul_lt (u A B : ℕ) (h : (B + 1) * A + B + 1 < u * (B + 1)) : (B + 1) * (A + 1) < (B + 1) * u := by
    linarith
  have h_lt_of_eq (u A B : ℕ) (h : (B + 1) * A + B + 1 < u * (B + 1)) : A + u * B + 1 < u * (B + 1) := by
    linarith [Nat.lt_of_mul_lt_mul_left (h_mul_lt u A B h)]
  have h_add_mul_lt (u w A B : ℕ) (hA : A < u) (hB : B < w) (h : w * A + B + 1 < u * w) : A + u * B + 1 < u * w := by
    rcases eq_or_lt_of_le (succ_le_of_lt hB) with rfl | hB'
    · exact h_lt_of_eq u A B h
    · exact h_lt_of_lt u w A B hA hB'
  have h_mul_mod (u w A B : ℕ) (hA : A < u) (hB : B < w) (h : w * A + B < u * w - 1) : u * (w * A + B) % (u * w - 1) = A + u * B := by
    rw [h_mul_eq u w A B (Nat.mul_pos (Nat.zero_lt_of_lt hA) (Nat.zero_lt_of_lt hB)), add_mul_mod_self_left]
    exact mod_eq_of_lt (Nat.lt_sub_of_add_lt (h_add_mul_lt u w A B hA hB (Nat.add_lt_of_lt_sub h)))
  have h_lt_mul : a < b ^ i * b ^ k - 1 := by
    rwa [← pow_add]
  have h_pow_pos : 0 < b ^ k := Nat.pos_of_ne_zero fun h => Nat.not_lt_zero a (by simpa [h] using h_lt_mul)
  have h_div_lt : a / b ^ k < b ^ i := (Nat.div_lt_iff_lt_mul h_pow_pos).2 (h_lt_mul.trans_le (Nat.sub_le _ _))
  show b ^ i * a % (b ^ (i + k) - 1) = a / b ^ k + b ^ i * (a % b ^ k)
  rw [← h_mul_mod (b ^ i) (b ^ k) (a / b ^ k) (a % b ^ k) h_div_lt (mod_lt _ h_pow_pos) (by rwa [Nat.div_add_mod]), Nat.div_add_mod, pow_add]

open _root_.Nat in
open _root_.Finset in
/-- The sum of all rotations of a number, from its digit sum.
(Tau Ceti: `Nat.sub_one_mul_sum_pow_mul_mod_eq_mul_sum_digits`) -/
theorem Nat.sub_one_mul_sum_pow_mul_mod_eq_mul_sum_digits {b f a : ℕ} (ha : a < b ^ f - 1) :
    (b - 1) * ∑ i ∈ range f, b ^ i * a % (b ^ f - 1) = (b ^ f - 1) * (digits b a).sum := by
  have h_sub_eq_zero (hb : b ≤ 1) : b ^ f - 1 = 0 := Nat.sub_eq_zero_of_le (pow_le_one₀ (Nat.zero_le b) hb)
  have h_one_lt : 1 < b := lt_of_not_ge fun hb => Nat.not_lt_zero a (h_sub_eq_zero hb ▸ ha)
  have h_one_le_pow : 1 ≤ b ^ f := one_le_pow f b (Nat.zero_lt_of_lt h_one_lt)
  have h_add_sub (i : ℕ) (hi : i < f) : i + (f - i) = f := Nat.add_sub_of_le hi.le
  have h_sub_add_one (i : ℕ) (hi : i < f) : f - 1 - i + 1 = f - i := by
    omega
  have h_pow_mul_pow (i : ℕ) (hi : i < f) : b ^ i * b ^ (f - i) = b ^ f - 1 + 1 := by
    rw [← pow_add, h_add_sub i hi, Nat.sub_add_cancel h_one_le_pow]
  have h_mod (i : ℕ) (hi : i < f) : b ^ i * a % (b ^ f - 1) = a / b ^ (f - i) + b ^ i * (a % b ^ (f - i)) := by
    simpa only [h_add_sub i hi] using pow_mul_mod_pow_add_sub_one (b := b) (i := i) (k := f - i) (a := a) (by rwa [h_add_sub i hi])
  have h_add_mul (u w A B N : ℕ) (h : u * w = N + 1) : A + u * B + N * A = u * (w * A + B) := by
    rw [mul_add, ← mul_assoc, h]
    ring
  have h_term (i : ℕ) (hi : i < f) : b ^ i * a % (b ^ f - 1) + (b ^ f - 1) * (a / b ^ (f - 1 - i + 1)) = b ^ i * a := by
    rw [h_mod i hi, h_sub_add_one i hi, h_add_mul _ _ _ _ _ (h_pow_mul_pow i hi), Nat.div_add_mod]
  have h_sum : ∑ i ∈ range f, b ^ i * a % (b ^ f - 1) + (b ^ f - 1) * ∑ i ∈ range f, a / b ^ (i + 1) = (∑ i ∈ range f, b ^ i) * a := by
    rw [← sum_range_reflect (fun j => a / b ^ (j + 1)) f, mul_sum, ← sum_add_distrib, sum_mul]
    exact sum_congr rfl fun i hi => h_term i (mem_range.1 hi)
  have h_geom : (∑ i ∈ range f, b ^ i) * (b - 1) = b ^ f - 1 := geom_sum_mul_of_one_le h_one_lt.le f
  have h_legendre : (b - 1) * ∑ i ∈ range f, a / b ^ (i + 1) + (digits b a).sum = a := by
    rw [sub_one_mul_sum_div_pow_succ_eq_sub_sum_digits (ha.trans_le (Nat.sub_le _ _)), Nat.sub_add_cancel (digit_sum_le b a)]
  have h_cancel (S T G s c N : ℕ) (h₁ : S + N * T = G * a) (h₂ : G * c = N) (h₃ : c * T + s = a) : c * S + N * (c * T) = N * s + N * (c * T) :=
    calc c * S + N * (c * T) = c * (S + N * T) := by ring
      _ = G * c * a := by rw [h₁]; ring
      _ = N * (c * T + s) := by rw [h₂, h₃]
      _ = N * s + N * (c * T) := by ring
  show (b - 1) * ∑ i ∈ range f, b ^ i * a % (b ^ f - 1) = (b ^ f - 1) * (digits b a).sum
  exact Nat.add_right_cancel (h_cancel _ _ _ _ _ _ h_sum h_geom h_legendre)

end Paclib
