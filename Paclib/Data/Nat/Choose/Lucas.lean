/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Choose.Lucas`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Nat in
/-- When `p` divides a binomial coefficient, by splitting off the last digits.
(Tau Ceti: `Nat.dvd_choose_add_mul_iff`) -/
theorem Nat.dvd_choose_add_mul_iff {p : ℕ} [hp : Fact p.Prime] {q r a b : ℕ} (hr : r < p) (ha : a < p) :
    p ∣ (r + p * q).choose (a + p * b) ↔ r < a ∨ p ∣ q.choose b := by
  have hp0 : 0 < p := hp.out.pos
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := r + p * q)
    (k := a + p * b)
  simp only [add_mul_mod_self_left, mod_eq_of_lt hr, mod_eq_of_lt ha, add_mul_div_left _ _ hp0,
    div_eq_of_lt hr, div_eq_of_lt ha, zero_add] at h
  rw [h.dvd_iff dvd_rfl, hp.out.dvd_mul]
  refine or_congr_left ⟨fun hra => ?_, fun hra => by simp [choose_eq_zero_of_lt hra]⟩
  by_contra! har
  exact (hp.out.coprime_iff_not_dvd.mp (hp.out.coprime_choose_of_lt hr har)) hra

open _root_.Nat _root_.Finset in
/-- The number of entries of a row that `p` does not divide, by splitting off the last digit.
(Tau Ceti: `Nat.card_filter_not_dvd_choose_add_mul`) -/
theorem Nat.card_filter_not_dvd_choose_add_mul {p : ℕ} [hp : Fact p.Prime] {q r : ℕ} (hr : r < p) :
    #{k ∈ range (r + p * q + 1) | ¬p ∣ (r + p * q).choose k} =
      (r + 1) * #{k ∈ range (q + 1) | ¬p ∣ q.choose k} := by
  have mem_filter_range_not_dvd_choose : ∀ {n k : ℕ},
      k ∈ {k ∈ range (n + 1) | ¬p ∣ n.choose k} ↔ ¬p ∣ n.choose k := by
    intro n k
    rw [mem_filter, mem_range, Nat.lt_succ_iff, and_iff_right_iff_imp]
    intro h
    by_contra hk
    exact h (by simp [choose_eq_zero_of_lt (not_le.1 hk)])
  have hp0 : 0 < p := hp.out.pos
  rw [← card_range (r + 1), ← card_product]
  refine card_nbij' (fun k => (k % p, k / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_coe, mem_filter_range_not_dvd_choose, ← mod_add_div k p,
      dvd_choose_add_mul_iff hr (mod_lt _ hp0), not_or, not_lt] at hk
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_add_one_iff.mpr hk.1),
      mem_filter_range_not_dvd_choose.mpr hk.2⟩
  · rintro ⟨a, b⟩ hab
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, mem_coe,
      mem_filter_range_not_dvd_choose] at hab
    rw [mem_coe, mem_filter_range_not_dvd_choose, dvd_choose_add_mul_iff hr (by omega), not_or,
      not_lt]
    exact ⟨Nat.lt_add_one_iff.mp hab.1, hab.2⟩
  · intro k _
    exact mod_add_div k p
  · rintro ⟨a, b⟩ hab
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hab
    have ha : a < p := by omega
    simp [add_mul_mod_self_left, mod_eq_of_lt ha, add_mul_div_left _ _ hp0, div_eq_of_lt ha]

open _root_.Nat _root_.Finset in
/-- Fine's theorem: the number of entries of the row `n` that `p` does not divide is the product of the digits of `n` in base `p`, each plus one.
(Tau Ceti: `Nat.card_filter_not_dvd_choose`) -/
theorem Nat.card_filter_not_dvd_choose {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    #{k ∈ range (n + 1) | ¬p ∣ n.choose k} = ((p.digits n).map (· + 1)).prod := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [filter_singleton, hp.out.ne_one]
    have key := card_filter_not_dvd_choose_add_mul (q := n / p) (mod_lt n hp.out.pos)
    rw [mod_add_div] at key
    rw [key, digits_eq_cons_digits_div hp.out.one_lt hn, List.map_cons, List.prod_cons,
      ih _ (div_lt_self (pos_of_ne_zero hn) hp.out.one_lt)]

open _root_.Nat _root_.Finset in
/-- When `p` divides no entry of a row, by splitting off the last digit.
(Tau Ceti: `Nat.forall_not_dvd_choose_add_mul_iff`) -/
theorem Nat.forall_not_dvd_choose_add_mul_iff {p : ℕ} [hp : Fact p.Prime] {q r : ℕ} (hr : r < p) :
    (∀ k ≤ r + p * q, ¬p ∣ (r + p * q).choose k) ↔
      (q = 0 ∨ r + 1 = p) ∧ ∀ k ≤ q, ¬p ∣ q.choose k := by
  have hp0 : 0 < p := hp.out.pos
  constructor
  · intro h
    refine ⟨?_, fun b hb => ?_⟩
    · -- Otherwise the digit `r + 1 < p` gives a binomial coefficient divisible by `p`.
      by_contra! hq
      have hrp : r + 1 < p := lt_of_le_of_ne hr hq.2
      have hle : r + 1 ≤ r + p * q := by
        have := Nat.le_mul_of_pos_right p (pos_of_ne_zero hq.1)
        omega
      refine h (r + 1 + p * 0) (by simpa using hle) ?_
      exact (dvd_choose_add_mul_iff hr hrp).mpr (Or.inl (lt_succ_self r))
    · have := h (0 + p * b) (by have := mul_le_mul_left p hb; omega)
      rwa [dvd_choose_add_mul_iff hr hp0, not_or, and_iff_right (by omega)] at this
  · rintro ⟨hrq, h⟩ k hk
    rw [← mod_add_div k p, dvd_choose_add_mul_iff hr (mod_lt _ hp0), not_or, not_lt]
    have hkq : k / p ≤ q := by
      have : k < (q + 1) * p := by rw [add_one_mul, mul_comm q p]; omega
      exact Nat.lt_add_one_iff.mp ((div_lt_iff_lt_mul hp0).mpr this)
    refine ⟨?_, h _ hkq⟩
    rcases hrq with rfl | hrp
    · rw [mul_zero, add_zero] at hk
      exact (mod_le k p).trans hk
    · have := mod_lt k hp0
      omega

open _root_.Nat _root_.Finset in
/-- `p` divides no entry of the row `n` exactly if `n + 1` is a power of `p` times a number from `1` to `p`.
(Tau Ceti: `Nat.forall_not_dvd_choose_iff`) -/
theorem Nat.forall_not_dvd_choose_iff {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    (∀ k ≤ n, ¬p ∣ n.choose k) ↔ ∃ a < p, ∃ m, n + 1 = (a + 1) * p ^ m := by
  have hp0 : 0 < p := hp.out.pos
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨r, q, hr, rfl⟩ : ∃ r q, r < p ∧ r + p * q = n :=
      ⟨n % p, n / p, mod_lt n hp0, mod_add_div n p⟩
    rw [forall_not_dvd_choose_add_mul_iff hr]
    rcases eq_or_ne q 0 with rfl | hq
    · -- A single digit: all binomial coefficients are prime to `p`, and `r + 1 = (r + 1) p⁰`.
      exact iff_of_true ⟨Or.inl rfl, by simp [hp.out.ne_one]⟩ ⟨r, hr, 0, by simp⟩
    have hpq : p ≤ p * q := Nat.le_mul_of_pos_right p (pos_of_ne_zero hq)
    have hqlt : q < r + p * q := by nlinarith [hp.out.two_le, pos_of_ne_zero hq]
    rw [or_iff_right hq]
    constructor
    · rintro ⟨hrp, h⟩
      obtain ⟨a, ha, m, hm⟩ := (ih q hqlt).mp h
      refine ⟨a, ha, m + 1, ?_⟩
      calc r + p * q + 1 = p * (q + 1) := by rw [← hrp]; ring
        _ = (a + 1) * p ^ (m + 1) := by rw [hm]; ring
    · rintro ⟨a, ha, m, hm⟩
      rcases m with _ | m
      · -- `r + p q + 1 ≥ p + 1` cannot equal `a + 1 ≤ p`.
        rw [pow_zero, mul_one] at hm
        omega
      have hdvd : p ∣ r + 1 := by
        have h1 : p ∣ r + 1 + p * q := ⟨(a + 1) * p ^ m, by rw [add_right_comm, hm]; ring⟩
        exact (Nat.dvd_add_left (dvd_mul_right p q)).mp h1
      have hrp : r + 1 = p := le_antisymm hr (le_of_dvd (succ_pos r) hdvd)
      refine ⟨hrp, (ih q hqlt).mpr ⟨a, ha, m, Nat.eq_of_mul_eq_mul_left hp0 ?_⟩⟩
      calc p * (q + 1) = r + p * q + 1 := by rw [← hrp]; ring
        _ = p * ((a + 1) * p ^ m) := by rw [hm]; ring

open _root_.Choose in
/-- Modulo `p`, a last digit of the upper index does not matter if that of the lower index is `0`.
(Tau Ceti: `Choose.choose_mul_add_mul_modEq_choose_nat`) -/
theorem Choose.choose_mul_add_mul_modEq_choose_nat {p a b c : ℕ} [Fact p.Prime] (hc : c < p) :
    Nat.choose (p * a + c) (p * b) ≡ Nat.choose a b [MOD p] := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.mul_add_div hp, Nat.div_eq_of_lt hc, add_zero,
    Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp, Nat.choose_zero_right, one_mul]

open _root_.Choose in
/-- `(n - 1).choose (p - 1)` is `1` modulo `p` for a multiple `n` of `p`.
(Tau Ceti: `Choose.choose_sub_one_sub_one_modEq_one`) -/
theorem Choose.choose_sub_one_sub_one_modEq_one {p : ℕ} [Fact p.Prime] {n : ℕ} (hpn : p ∣ n) (hn : n ≠ 0) :
    Nat.choose (n - 1) (p - 1) ≡ 1 [MOD p] := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h₁ : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  have h₂ : (p - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
  have hmod : (n - 1) % p = p - 1 := by
    obtain ⟨q, rfl⟩ := hpn
    have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (right_ne_zero_of_mul hn)
    have hpq : p ≤ p * q := Nat.le_mul_of_pos_right p hq
    have hsplit : p * q - 1 = p - 1 + p * (q - 1) := by rw [Nat.mul_sub_one]; omega
    rw [hsplit, Nat.add_mul_mod_self_left, h₁]
  refine choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
  rw [hmod, h₁, h₂, Nat.choose_self, Nat.choose_zero_right]

open _root_.Choose in
/-- `n.choose (p ^ k)` is `n / p ^ k` modulo `p`.
(Tau Ceti: `Choose.choose_pow_modEq_div_nat`) -/
theorem Choose.choose_pow_modEq_div_nat {p : ℕ} [Fact p.Prime] (n k : ℕ) : Nat.choose n (p ^ k) ≡ n / p ^ k [MOD p] := by
  induction k generalizing n with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    have hp : 0 < p := (Fact.out : p.Prime).pos
    refine choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
    rw [pow_succ', Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp, Nat.choose_zero_right,
      one_mul, ← Nat.div_div_eq_div_mul]
    exact ih (n / p)

end Paclib
