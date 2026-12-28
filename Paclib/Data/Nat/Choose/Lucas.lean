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
  have h_modEq_choose := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := r + p * q)
    (k := a + p * b)
  have h_modEq : (r + p * q).choose (a + p * b) ≡ r.choose a * q.choose b [MOD p] := by
    simpa only
      [add_mul_mod_self_left, mod_eq_of_lt hr, mod_eq_of_lt ha, add_mul_div_left _ _ hp0, div_eq_of_lt hr, div_eq_of_lt ha,
      zero_add] using h_modEq_choose
  show p ∣ (r + p * q).choose (a + p * b) ↔ r < a ∨ p ∣ q.choose b
  rw [h_modEq.dvd_iff dvd_rfl, hp.out.dvd_mul]
  refine or_congr_left ⟨fun hra => ?_, fun hra => by simp [choose_eq_zero_of_lt hra]⟩
  by_contra! har
  exact (hp.out.coprime_iff_not_dvd.mp (hp.out.coprime_choose_of_lt hr har)) hra

open _root_.Nat _root_.Finset in
/-- The number of entries of a row that `p` does not divide, by splitting off the last digit.
(Tau Ceti: `Nat.card_filter_not_dvd_choose_add_mul`) -/
theorem Nat.card_filter_not_dvd_choose_add_mul {p : ℕ} [hp : Fact p.Prime] {q r : ℕ} (hr : r < p) :
    #{k ∈ range (r + p * q + 1) | ¬p ∣ (r + p * q).choose k} =
      (r + 1) * #{k ∈ range (q + 1) | ¬p ∣ q.choose k} := by
  have h_pos : 0 < p := hp.out.pos
  have h_le (n k : ℕ) (h : ¬p ∣ n.choose k) : k ≤ n := not_lt.1 fun hk => h (by simp [choose_eq_zero_of_lt hk])
  have h_mem (n k : ℕ) : k ∈ {k ∈ range (n + 1) | ¬p ∣ n.choose k} ↔ ¬p ∣ n.choose k := by
    rw [mem_filter, mem_range, Nat.lt_succ_iff, and_iff_right_iff_imp]
    exact h_le n k
  have h_mem_add_mul (a b : ℕ) (ha : a < p) :
      a + p * b ∈ {k ∈ range (r + p * q + 1) | ¬p ∣ (r + p * q).choose k} ↔ a ≤ r ∧ ¬p ∣ q.choose b := by
    rw [h_mem, dvd_choose_add_mul_iff hr ha, not_or, not_lt]
  have h_mem_product (x : ℕ × ℕ) : x ∈ range (r + 1) ×ˢ {k ∈ range (q + 1) | ¬p ∣ q.choose k} ↔ x.1 ≤ r ∧ ¬p ∣ q.choose x.2 := by
    rw [mem_product, mem_range, h_mem, Nat.lt_succ_iff]
  have h_mapsTo (k : ℕ) (hk : k ∈ {k ∈ range (r + p * q + 1) | ¬p ∣ (r + p * q).choose k}) :
      (k % p, k / p) ∈ range (r + 1) ×ˢ {k ∈ range (q + 1) | ¬p ∣ q.choose k} :=
    (h_mem_product _).2 ((h_mem_add_mul _ _ (mod_lt k h_pos)).1 (by rwa [mod_add_div]))
  have h_mapsTo_add_mul (x : ℕ × ℕ) (hx : x.1 ≤ r ∧ ¬p ∣ q.choose x.2) :
      x.1 + p * x.2 ∈ {k ∈ range (r + p * q + 1) | ¬p ∣ (r + p * q).choose k} :=
    (h_mem_add_mul _ _ (hx.1.trans_lt hr)).2 hx
  have h_mod_div (x : ℕ × ℕ) (hx : x.1 < p) : ((x.1 + p * x.2) % p, (x.1 + p * x.2) / p) = x := by
    simp [add_mul_mod_self_left, mod_eq_of_lt hx, add_mul_div_left _ _ h_pos, div_eq_of_lt hx]
  show #{k ∈ range (r + p * q + 1) | ¬p ∣ (r + p * q).choose k} = (r + 1) * #{k ∈ range (q + 1) | ¬p ∣ q.choose k}
  rw [← card_range (r + 1), ← card_product]
  exact card_nbij' (fun k => (k % p, k / p)) (fun x => x.1 + p * x.2) h_mapsTo
    (fun x hx => h_mapsTo_add_mul x ((h_mem_product x).1 hx)) (fun k _ => mod_add_div k p)
    fun x hx => h_mod_div x (((h_mem_product x).1 hx).1.trans_lt hr)

open _root_.Nat _root_.Finset in
/-- Fine's theorem: the number of entries of the row `n` that `p` does not divide is the product of the digits of `n` in base `p`, each plus one.
(Tau Ceti: `Nat.card_filter_not_dvd_choose`) -/
theorem Nat.card_filter_not_dvd_choose {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    #{k ∈ range (n + 1) | ¬p ∣ n.choose k} = ((p.digits n).map (· + 1)).prod := by
  have h_zero : #{k ∈ range (0 + 1) | ¬p ∣ (0 : ℕ).choose k} = ((p.digits 0).map (· + 1)).prod := by
    simp [filter_singleton, hp.out.ne_one]
  have h_mod_div (n : ℕ) : #{k ∈ range (n + 1) | ¬p ∣ n.choose k} = (n % p + 1) * #{k ∈ range (n / p + 1) | ¬p ∣ (n / p).choose k} := by
    simpa only [mod_add_div] using card_filter_not_dvd_choose_add_mul (q := n / p) (mod_lt n hp.out.pos)
  have h_of_ne_zero (n : ℕ) (ih : ∀ m < n, #{k ∈ range (m + 1) | ¬p ∣ m.choose k} = ((p.digits m).map (· + 1)).prod) (hn : n ≠ 0) :
      #{k ∈ range (n + 1) | ¬p ∣ n.choose k} = ((p.digits n).map (· + 1)).prod := by
    rw [h_mod_div, digits_eq_cons_digits_div hp.out.one_lt hn, List.map_cons, List.prod_cons,
      ih _ (div_lt_self (pos_of_ne_zero hn) hp.out.one_lt)]
  have h_ind (n : ℕ) (ih : ∀ m < n, #{k ∈ range (m + 1) | ¬p ∣ m.choose k} = ((p.digits m).map (· + 1)).prod) :
      #{k ∈ range (n + 1) | ¬p ∣ n.choose k} = ((p.digits n).map (· + 1)).prod := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact h_zero
    · exact h_of_ne_zero n ih hn
  show #{k ∈ range (n + 1) | ¬p ∣ n.choose k} = ((p.digits n).map (· + 1)).prod
  induction n using Nat.strong_induction_on with
  | _ n ih => exact h_ind n ih

open _root_.Nat _root_.Finset in
/-- When `p` divides no entry of a row, by splitting off the last digit.
(Tau Ceti: `Nat.forall_not_dvd_choose_add_mul_iff`) -/
theorem Nat.forall_not_dvd_choose_add_mul_iff {p : ℕ} [hp : Fact p.Prime] {q r : ℕ} (hr : r < p) :
    (∀ k ≤ r + p * q, ¬p ∣ (r + p * q).choose k) ↔
      (q = 0 ∨ r + 1 = p) ∧ ∀ k ≤ q, ¬p ∣ q.choose k := by
  have h_pos : 0 < p := hp.out.pos
  have h_add_one_le (hq : q ≠ 0) : r + 1 ≤ r + p * q := Nat.add_le_add_left (Nat.mul_pos h_pos (pos_of_ne_zero hq)) r
  have h_dvd (hr' : r + 1 ≠ p) : p ∣ (r + p * q).choose (r + 1) := by
    simpa using (dvd_choose_add_mul_iff (q := q) (b := 0) hr (lt_of_le_of_ne hr hr')).2 (Or.inl (lt_succ_self r))
  have h_or (h : ∀ k ≤ r + p * q, ¬p ∣ (r + p * q).choose k) : q = 0 ∨ r + 1 = p :=
    or_iff_not_imp_left.2 fun hq => not_not.1 fun hr' => h (r + 1) (h_add_one_le hq) (h_dvd hr')
  have h_mul_le (b : ℕ) (hb : b ≤ q) : 0 + p * b ≤ r + p * q := Nat.add_le_add (Nat.zero_le r) (Nat.mul_le_mul_left p hb)
  have h_not_dvd (h : ∀ k ≤ r + p * q, ¬p ∣ (r + p * q).choose k) (b : ℕ) (hb : b ≤ q) : ¬p ∣ q.choose b :=
    fun hd => h (0 + p * b) (h_mul_le b hb) ((dvd_choose_add_mul_iff hr h_pos).2 (Or.inr hd))
  have h_lt_mul (k : ℕ) (hk : k ≤ r + p * q) : k < (q + 1) * p := by
    linarith
  have h_div_le (k : ℕ) (hk : k ≤ r + p * q) : k / p ≤ q := Nat.lt_succ_iff.1 ((div_lt_iff_lt_mul h_pos).2 (h_lt_mul k hk))
  have h_mod_le_of_eq_zero (k : ℕ) (hq : q = 0) (hk : k ≤ r + p * q) : k % p ≤ r :=
    (mod_le k p).trans (by simpa [hq] using hk)
  have h_mod_le_of_eq (k : ℕ) (hr' : r + 1 = p) : k % p ≤ r := Nat.lt_succ_iff.1 ((mod_lt k h_pos).trans_eq hr'.symm)
  have h_mod_le (k : ℕ) (hrq : q = 0 ∨ r + 1 = p) (hk : k ≤ r + p * q) : k % p ≤ r :=
    hrq.elim (fun hq => h_mod_le_of_eq_zero k hq hk) (h_mod_le_of_eq k)
  have h_not_dvd_choose (hrq : q = 0 ∨ r + 1 = p) (h : ∀ k ≤ q, ¬p ∣ q.choose k) (k : ℕ) (hk : k ≤ r + p * q) :
      ¬p ∣ (r + p * q).choose k := by
    rw [← mod_add_div k p, dvd_choose_add_mul_iff hr (mod_lt k h_pos), not_or, not_lt]
    exact ⟨h_mod_le k hrq hk, h _ (h_div_le k hk)⟩
  show (∀ k ≤ r + p * q, ¬p ∣ (r + p * q).choose k) ↔ (q = 0 ∨ r + 1 = p) ∧ ∀ k ≤ q, ¬p ∣ q.choose k
  exact ⟨fun h => ⟨h_or h, h_not_dvd h⟩, fun h => h_not_dvd_choose h.1 h.2⟩

open _root_.Nat _root_.Finset in
/-- `p` divides no entry of the row `n` exactly if `n + 1` is a power of `p` times a number from `1` to `p`.
(Tau Ceti: `Nat.forall_not_dvd_choose_iff`) -/
theorem Nat.forall_not_dvd_choose_iff {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    (∀ k ≤ n, ¬p ∣ n.choose k) ↔ ∃ a < p, ∃ m, n + 1 = (a + 1) * p ^ m := by
  have h_pos : 0 < p := hp.out.pos
  have h_le_mul (q : ℕ) (hq : q ≠ 0) : p ≤ p * q := Nat.le_mul_of_pos_right p (pos_of_ne_zero hq)
  have h_lt (r q : ℕ) (hq : q ≠ 0) : q < r + p * q := by
    nlinarith [hp.out.two_le, pos_of_ne_zero hq]
  have h_digit (r : ℕ) (hr : r < p) :
      ((0 = 0 ∨ r + 1 = p) ∧ ∀ k ≤ 0, ¬p ∣ choose 0 k) ↔ ∃ a < p, ∃ m, r + p * 0 + 1 = (a + 1) * p ^ m :=
    iff_of_true ⟨Or.inl rfl, by simp [hp.out.ne_one]⟩ ⟨r, hr, 0, by simp⟩
  have h_add_one (r q : ℕ) (hr : r + 1 = p) : r + p * q + 1 = p * (q + 1) := by
    rw [mul_add_one, ← hr]
    ring
  have h_eq_mul_pow (r q a m : ℕ) (hr : r + 1 = p) (hm : q + 1 = (a + 1) * p ^ m) : r + p * q + 1 = (a + 1) * p ^ (m + 1) := by
    rw [h_add_one r q hr, hm]
    ring
  have h_dvd (r q a m : ℕ) (hm : r + p * q + 1 = (a + 1) * p ^ (m + 1)) : p ∣ r + 1 :=
    (Nat.dvd_add_left (dvd_mul_right p q)).1 ⟨(a + 1) * p ^ m, by rw [add_right_comm, hm]; ring⟩
  have h_add_one_eq (r q a m : ℕ) (hr : r < p) (hm : r + p * q + 1 = (a + 1) * p ^ (m + 1)) : r + 1 = p :=
    le_antisymm hr (le_of_dvd (succ_pos r) (h_dvd r q a m hm))
  have h_mul_eq (r q a m : ℕ) (hr : r + 1 = p) (hm : r + p * q + 1 = (a + 1) * p ^ (m + 1)) : p * (q + 1) = p * ((a + 1) * p ^ m) := by
    rw [← h_add_one r q hr, hm]
    ring
  have h_false (r q a : ℕ) (hq : p ≤ p * q) (ha : a < p) (hm : r + p * q = a) : False := by
    omega
  have h_mp (r q : ℕ) : (r + 1 = p ∧ ∃ a < p, ∃ m, q + 1 = (a + 1) * p ^ m) → ∃ a < p, ∃ m, r + p * q + 1 = (a + 1) * p ^ m := by
    rintro ⟨hr, a, ha, m, hm⟩
    exact ⟨a, ha, m + 1, h_eq_mul_pow r q a m hr hm⟩
  have h_mpr_zero (r q a : ℕ) (hq : q ≠ 0) (ha : a < p) (hm : r + p * q + 1 = (a + 1) * p ^ 0) : r + 1 = p ∧ ∃ a < p, ∃ m, q + 1 = (a + 1) * p ^ m :=
    (h_false r q a (h_le_mul q hq) ha (by simpa using hm)).elim
  have h_eq_mul_pow_of_succ (r q a m : ℕ) (hr : r + 1 = p) (hm : r + p * q + 1 = (a + 1) * p ^ (m + 1)) : q + 1 = (a + 1) * p ^ m :=
    Nat.eq_of_mul_eq_mul_left h_pos (h_mul_eq r q a m hr hm)
  have h_mpr_succ (r q a m : ℕ) (hr : r < p) (ha : a < p) (hm : r + p * q + 1 = (a + 1) * p ^ (m + 1)) :
      r + 1 = p ∧ ∃ a < p, ∃ m, q + 1 = (a + 1) * p ^ m :=
    ⟨h_add_one_eq r q a m hr hm, a, ha, m, h_eq_mul_pow_of_succ r q a m (h_add_one_eq r q a m hr hm) hm⟩
  have h_mpr (r q : ℕ) (hr : r < p) (hq : q ≠ 0) :
      (∃ a < p, ∃ m, r + p * q + 1 = (a + 1) * p ^ m) → r + 1 = p ∧ ∃ a < p, ∃ m, q + 1 = (a + 1) * p ^ m := by
    rintro ⟨a, ha, _ | m, hm⟩
    · exact h_mpr_zero r q a hq ha hm
    · exact h_mpr_succ r q a m hr ha hm
  have h_of_ne_zero (r q : ℕ) (hr : r < p) (hq : q ≠ 0)
      (ih : ∀ n < r + p * q, (∀ k ≤ n, ¬p ∣ n.choose k) ↔ ∃ a < p, ∃ m, n + 1 = (a + 1) * p ^ m) :
      (∀ k ≤ r + p * q, ¬p ∣ (r + p * q).choose k) ↔ ∃ a < p, ∃ m, r + p * q + 1 = (a + 1) * p ^ m := by
    rw [forall_not_dvd_choose_add_mul_iff hr, or_iff_right hq, ih q (h_lt r q hq)]
    exact ⟨h_mp r q, h_mpr r q hr hq⟩
  have h_of_eq_zero (r : ℕ) (hr : r < p) : (∀ k ≤ r + p * 0, ¬p ∣ (r + p * 0).choose k) ↔ ∃ a < p, ∃ m, r + p * 0 + 1 = (a + 1) * p ^ m :=
    (forall_not_dvd_choose_add_mul_iff hr).trans (h_digit r hr)
  have h_add_mul (r q : ℕ) (hr : r < p) (ih : ∀ n < r + p * q, (∀ k ≤ n, ¬p ∣ n.choose k) ↔ ∃ a < p, ∃ m, n + 1 = (a + 1) * p ^ m) :
      (∀ k ≤ r + p * q, ¬p ∣ (r + p * q).choose k) ↔ ∃ a < p, ∃ m, r + p * q + 1 = (a + 1) * p ^ m := by
    rcases eq_or_ne q 0 with rfl | hq
    · exact h_of_eq_zero r hr
    · exact h_of_ne_zero r q hr hq ih
  have h_ind (n : ℕ) (ih : ∀ l < n, (∀ k ≤ l, ¬p ∣ l.choose k) ↔ ∃ a < p, ∃ m, l + 1 = (a + 1) * p ^ m) :
      (∀ k ≤ n, ¬p ∣ n.choose k) ↔ ∃ a < p, ∃ m, n + 1 = (a + 1) * p ^ m := by
    simpa only [mod_add_div] using h_add_mul (n % p) (n / p) (mod_lt n h_pos) (by simpa only [mod_add_div] using ih)
  show (∀ k ≤ n, ¬p ∣ n.choose k) ↔ ∃ a < p, ∃ m, n + 1 = (a + 1) * p ^ m
  induction n using Nat.strongRecOn with
  | ind n ih => exact h_ind n ih

open _root_.Choose in
/-- Modulo `p`, a last digit of the upper index does not matter if that of the lower index is `0`.
(Tau Ceti: `Choose.choose_mul_add_mul_modEq_choose_nat`) -/
theorem Choose.choose_mul_add_mul_modEq_choose_nat {p a b c : ℕ} [Fact p.Prime] (hc : c < p) :
    Nat.choose (p * a + c) (p * b) ≡ Nat.choose a b [MOD p] := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  show Nat.choose (p * a + c) (p * b) ≡ Nat.choose a b [MOD p]
  refine choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.mul_add_div hp, Nat.div_eq_of_lt hc, add_zero,
    Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp, Nat.choose_zero_right, one_mul]

open _root_.Choose in
/-- `(n - 1).choose (p - 1)` is `1` modulo `p` for a multiple `n` of `p`.
(Tau Ceti: `Choose.choose_sub_one_sub_one_modEq_one`) -/
theorem Choose.choose_sub_one_sub_one_modEq_one {p : ℕ} [Fact p.Prime] {n : ℕ} (hpn : p ∣ n) (hn : n ≠ 0) :
    Nat.choose (n - 1) (p - 1) ≡ 1 [MOD p] := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h_sub_one_mod : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  have h_sub_one_div : (p - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
  have hq (q : ℕ) (hn : p * q ≠ 0) : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (right_ne_zero_of_mul hn)
  have hpq (q : ℕ) (hn : p * q ≠ 0) : p ≤ p * q := Nat.le_mul_of_pos_right p (hq q hn)
  have hsplit (q : ℕ) (hpq : p ≤ p * q) : p * q - 1 = p - 1 + p * (q - 1) := by
    rw [Nat.mul_sub_one]
    omega
  have h_mul_sub_one_mod (q : ℕ) (hpq : p ≤ p * q) : (p * q - 1) % p = p - 1 := by
    rw [hsplit q hpq, Nat.add_mul_mod_self_left, h_sub_one_mod]
  have hmod : (n - 1) % p = p - 1 := by
    obtain ⟨q, rfl⟩ := hpn
    exact h_mul_sub_one_mod q (hpq q hn)
  show Nat.choose (n - 1) (p - 1) ≡ 1 [MOD p]
  refine choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
  rw [hmod, h_sub_one_mod, h_sub_one_div, Nat.choose_self, Nat.choose_zero_right]

open _root_.Choose in
/-- `n.choose (p ^ k)` is `n / p ^ k` modulo `p`.
(Tau Ceti: `Choose.choose_pow_modEq_div_nat`) -/
theorem Choose.choose_pow_modEq_div_nat {p : ℕ} [Fact p.Prime] (n k : ℕ) : Nat.choose n (p ^ k) ≡ n / p ^ k [MOD p] := by
  have h_zero (n : ℕ) : Nat.choose n (p ^ 0) ≡ n / p ^ 0 [MOD p] := by
    simp [Nat.ModEq]
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_succ (k : ℕ) (ih : ∀ (n : ℕ), n.choose (p ^ k) ≡ n / p ^ k [MOD p]) (n : ℕ) :
      Nat.choose n (p ^ (k + 1)) ≡ n / p ^ (k + 1) [MOD p] := by
    refine choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
    rw [pow_succ', Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp, Nat.choose_zero_right,
      one_mul, ← Nat.div_div_eq_div_mul]
    exact ih (n / p)
  show Nat.choose n (p ^ k) ≡ n / p ^ k [MOD p]
  induction k generalizing n with
  | zero => exact h_zero n
  | succ k ih => exact h_succ k ih n

end Paclib
