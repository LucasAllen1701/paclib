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
  obtain _ | _ | b := b
  · omega
  · obtain rfl : j = 0 := by omega
    simp
  rcases eq_or_ne j 0 with rfl | hj0
  · rcases eq_or_ne y 0 with rfl | hy0
    · simp
    rw [digits_add _ (by omega) 0 y hj (Or.inr hy0)]
    simp
  rw [digits_add _ (by omega) j y hj (Or.inl hj0)]
  simp

open _root_.Nat in
/-- A product over the digits, by splitting off the last digit.
(Tau Ceti: `Nat.prod_map_digits_add_mul`) -/
theorem Nat.prod_map_digits_add_mul {M : Type*} [Monoid M] {g : ℕ → M} (hg : g 0 = 1) {b j : ℕ}
    (hj : j < b) (y : ℕ) :
    ((digits b (j + b * y)).map g).prod = g j * ((digits b y).map g).prod := by
  obtain _ | _ | b := b
  · omega
  · obtain rfl : j = 0 := by omega
    simp [hg]
  rcases eq_or_ne j 0 with rfl | hj0
  · rcases eq_or_ne y 0 with rfl | hy0
    · simp [hg]
    rw [digits_add _ (by omega) 0 y hj (Or.inr hy0)]
    simp
  rw [digits_add _ (by omega) j y hj (Or.inl hj0)]
  simp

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
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have hb : 1 < b := by
    by_contra hb
    interval_cases b <;> rcases f with _ | f <;> simp at ha <;> omega
  rw [← sub_one_mul_sum_log_div_pow_eq_sub_sum_digits]
  congr 1
  refine (sum_subset (range_subset_range.2 (log_lt_of_lt_pow ha0 ha)) fun j _ hj => ?_).symm
  rw [mem_range, not_lt] at hj
  exact div_eq_of_lt <| (lt_pow_succ_log_self hb a).trans_le <|
    Nat.pow_le_pow_right (by omega) (by omega)

open _root_.Nat in
/-- Multiplying by `b ^ i` modulo `b ^ (i + k) - 1` rotates the digits.
(Tau Ceti: `Nat.pow_mul_mod_pow_add_sub_one`) -/
theorem Nat.pow_mul_mod_pow_add_sub_one {b i k a : ℕ} (ha : a < b ^ (i + k) - 1) :
    b ^ i * a % (b ^ (i + k) - 1) = a / b ^ k + b ^ i * (a % b ^ k) := by
  rw [pow_add] at ha ⊢
  generalize b ^ i = u at ha ⊢
  generalize b ^ k = w at ha ⊢
  have hw : w ≠ 0 := by rintro rfl; simp at ha
  have hA : a / w < u := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
  have hB : a % w < w := mod_lt _ (Nat.pos_of_ne_zero hw)
  rw [← div_add_mod a w] at ha ⊢
  rw [mul_add_div (Nat.pos_of_ne_zero hw), mul_add_mod_self_left,
    div_eq_of_lt hB, mod_eq_of_lt hB, add_zero]
  generalize a / w = A at *
  generalize a % w = B at *
  obtain ⟨X, rfl⟩ : ∃ X, u = A + 1 + X := ⟨u - 1 - A, by omega⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, w = B + 1 + Y := ⟨w - 1 - B, by omega⟩
  have h1 : 1 ≤ (A + 1 + X) * (B + 1 + Y) := one_le_iff_ne_zero.2 (by positivity)
  have key : (A + 1 + X) * ((B + 1 + Y) * A + B) =
      (A + (A + 1 + X) * B) + ((A + 1 + X) * (B + 1 + Y) - 1) * A := by
    zify [h1]
    ring
  rw [key, add_mul_mod_self_left, mod_eq_of_lt]
  rw [Nat.lt_sub_iff_add_lt] at ha ⊢
  rcases Y with _ | Y
  · rcases X with _ | X
    · nlinarith
    · nlinarith
  · nlinarith

open _root_.Nat in
open _root_.Finset in
/-- The sum of all rotations of a number, from its digit sum.
(Tau Ceti: `Nat.sub_one_mul_sum_pow_mul_mod_eq_mul_sum_digits`) -/
theorem Nat.sub_one_mul_sum_pow_mul_mod_eq_mul_sum_digits {b f a : ℕ} (ha : a < b ^ f - 1) :
    (b - 1) * ∑ i ∈ range f, b ^ i * a % (b ^ f - 1) = (b ^ f - 1) * (digits b a).sum := by
  have hb : 1 < b := by
    by_contra hb
    interval_cases b <;> rcases f with _ | f <;> simp at ha
  have hN : b ^ f = (b ^ f - 1) + 1 := by have := one_le_pow f b (by omega); omega
  generalize b ^ f - 1 = N at ha hN ⊢
  have hterm (i : ℕ) (hi : i ∈ range f) :
      b ^ i * a % N + N * (a / b ^ (f - 1 - i + 1)) = b ^ i * a := by
    obtain ⟨k, rfl⟩ : ∃ k, f = i + k := ⟨f - i, by rw [mem_range] at hi; omega⟩
    have hmod := pow_mul_mod_pow_add_sub_one (b := b) (i := i) (k := k) (a := a) (by omega)
    rw [show b ^ (i + k) - 1 = N by omega] at hmod
    rw [show i + k - 1 - i + 1 = k by rw [mem_range] at hi; omega, hmod]
    have hNz : ((b : ℤ) ^ i * b ^ k) = N + 1 := by rw [← pow_add]; exact_mod_cast hN
    conv_rhs => rw [← div_add_mod a (b ^ k)]
    generalize a / b ^ k = A
    generalize a % b ^ k = B
    zify
    linear_combination (-A : ℤ) * hNz
  have hsum := sum_congr rfl hterm
  rw [sum_add_distrib, ← mul_sum, sum_range_reflect (fun j => a / b ^ (j + 1)) f,
    ← sum_mul] at hsum
  have hgeom := geom_sum_mul_of_one_le hb.le f
  rw [hN, Nat.add_sub_cancel] at hgeom
  have hleg := sub_one_mul_sum_div_pow_succ_eq_sub_sum_digits (show a < b ^ f by omega)
  have hs := digit_sum_le b a
  generalize ∑ i ∈ range f, b ^ i * a % N = S at hsum ⊢
  generalize ∑ i ∈ range f, a / b ^ (i + 1) = T at hsum hleg
  generalize ∑ i ∈ range f, b ^ i = G at hsum hgeom
  generalize (digits b a).sum = s at hs hleg ⊢
  generalize b - 1 = c at hgeom hleg ⊢
  zify [hs] at hsum hgeom hleg ⊢
  linear_combination (c : ℤ) * hsum + (a : ℤ) * hgeom - (N : ℤ) * hleg

end Paclib
