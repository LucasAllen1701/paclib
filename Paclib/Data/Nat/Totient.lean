/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Totient`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- The prime powers with totient `1` are `1` and `2`.
(Tau Ceti: `Nat.totient_prime_pow_eq_one_iff`) -/
theorem Nat.totient_prime_pow_eq_one_iff {p k : ℕ} (hp : p.Prime) :
    (p ^ k).totient = 1 ↔ k = 0 ∨ p = 2 ∧ k = 1 := by
  rw [Nat.totient_eq_one_iff, Nat.pow_eq_one, Nat.Prime.pow_eq_iff Nat.prime_two]
  simp [hp.ne_one]

/-- The numbers with totient at most two.
(Tau Ceti: `Nat.totient_le_two_iff`) -/
theorem Nat.totient_le_two_iff {n : ℕ} :
    n.totient ≤ 2 ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  have h_dvd {n : ℕ} (hn : 0 < n) (h : n.totient ≤ 2) (d : ℕ) (hd : d ∣ n) : d.totient ≤ 2 :=
    (Nat.le_of_dvd (Nat.totient_pos.2 hn) (Nat.totient_dvd_of_dvd hd)).trans h
  have h_sub_one_le (p : ℕ) (hp : p.Prime) (h : p.totient ≤ 2) : p - 1 ≤ 2 := by
    rwa [← Nat.totient_prime hp]
  have h_eq_or (p : ℕ) (hp : 2 ≤ p) (h : p - 1 ≤ 2) : p = 2 ∨ p = 3 := by
    omega
  have h_exists_two (hn : 0 < n) : ∃ a m, Odd m ∧ n = 2 ^ a * m := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have h_exists_three (m : ℕ) (hm : Odd m) : ∃ b k, ¬3 ∣ k ∧ m = 3 ^ b * k :=
    Nat.exists_eq_pow_mul_and_not_dvd hm.pos.ne' 3 (by norm_num)
  have h_not_two_dvd (b k : ℕ) (hm : Odd (3 ^ b * k)) : ¬2 ∣ k :=
    fun h => Nat.not_even_iff_odd.2 hm (even_iff_two_dvd.2 (h.mul_left _))
  have h_not_dvd (b k p : ℕ) (hm : Odd (3 ^ b * k)) (hk : ¬3 ∣ k) (hp : p = 2 ∨ p = 3) : ¬p ∣ k := by
    rcases hp with rfl | rfl
    · exact h_not_two_dvd b k hm
    · exact hk
  have h_eq_one (a b k : ℕ) (hm : Odd (3 ^ b * k)) (hk : ¬3 ∣ k) (h : ∀ d, d ∣ 2 ^ a * (3 ^ b * k) → d.totient ≤ 2) : k = 1 :=
    Nat.eq_one_iff_not_exists_prime_dvd.2 fun p hp hpk =>
      h_not_dvd b k p hm hk (h_eq_or p hp.two_le (h_sub_one_le p hp (h p ((hpk.mul_left _).mul_left _)))) hpk
  have h_le_two (a m : ℕ) (h : ∀ d, d ∣ 2 ^ a * m → d.totient ≤ 2) : a ≤ 2 :=
    not_lt.1 fun ha => absurd (h 8 ((Nat.pow_dvd_pow 2 ha).mul_right _)) (by decide)
  have h_le_one (a b m : ℕ) (h : ∀ d, d ∣ 2 ^ a * (3 ^ b * m) → d.totient ≤ 2) : b ≤ 1 :=
    not_lt.1 fun hb => absurd (h 9 (((Nat.pow_dvd_pow 3 hb).mul_right _).mul_left _)) (by decide)
  have h_finite (a b n : ℕ) (hn : n = 2 ^ a * (3 ^ b * 1)) (ha : a ≤ 2) (hb : b ≤ 1) (h : n.totient ≤ 2) :
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
    subst hn
    interval_cases a <;> interval_cases b <;> revert h <;> decide
  have h_of_eq (a b k : ℕ) (hm : Odd (3 ^ b * k)) (hk : ¬3 ∣ k) (hn : 0 < 2 ^ a * (3 ^ b * k)) (h : (2 ^ a * (3 ^ b * k)).totient ≤ 2) :
      2 ^ a * (3 ^ b * k) = 0 ∨ 2 ^ a * (3 ^ b * k) = 1 ∨ 2 ^ a * (3 ^ b * k) = 2 ∨ 2 ^ a * (3 ^ b * k) = 3 ∨ 2 ^ a * (3 ^ b * k) = 4 ∨
        2 ^ a * (3 ^ b * k) = 6 :=
    h_finite a b _ (by rw [h_eq_one a b k hm hk (h_dvd hn h)]) (h_le_two a _ (h_dvd hn h)) (h_le_one a b _ (h_dvd hn h)) h
  have h_of_pos (hn : 0 < n) (h : n.totient ≤ 2) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
    obtain ⟨a, m, hm, rfl⟩ := h_exists_two hn
    obtain ⟨b, k, hk, rfl⟩ := h_exists_three m hm
    exact h_of_eq a b k hm hk hn h
  have h_mp (h : n.totient ≤ 2) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact Or.inl hn
    · exact h_of_pos hn h
  have h_mpr : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 → n.totient ≤ 2 := by
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  show n.totient ≤ 2 ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6
  exact ⟨h_mp, h_mpr⟩

end Paclib
