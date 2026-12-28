/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Factorization.Basic
import Paclib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Factorization.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- The `p`-part of `N` survives when the part of another prime is removed.
(Tau Ceti: `Nat.ordProj_dvd_ordCompl_of_ne`) -/
theorem Nat.ordProj_dvd_ordCompl_of_ne {N : ℕ} {p q : ℕ} (hq : q.Prime) (hpq : p ≠ q) :
    p ^ N.factorization p ∣ N / q ^ N.factorization q := by
  have h_dvd_one (h : q ∣ p ^ N.factorization p) (hp : ¬Nat.Prime p) : q ∣ 1 := by
    rwa [Nat.factorization_eq_zero_of_not_prime N hp, pow_zero] at h
  have h_not_dvd_of_prime (hp : p.Prime) : ¬q ∣ p ^ N.factorization p := fun h => hpq (Nat.prime_eq_prime_of_dvd_pow hq hp h).symm
  have h_not_dvd_of_not_prime (hp : ¬p.Prime) : ¬q ∣ p ^ N.factorization p := fun h => hq.not_dvd_one (h_dvd_one h hp)
  have h_not_dvd : ¬q ∣ p ^ N.factorization p := by
    by_cases hp : p.Prime
    · exact h_not_dvd_of_prime hp
    · exact h_not_dvd_of_not_prime hp
  show p ^ N.factorization p ∣ N / q ^ N.factorization q
  exact Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.ordProj_dvd N p) h_not_dvd

/-- The smallest prime factor is one of the prime factors.
(Tau Ceti: `Nat.minFac_mem_primeFactors`) -/
theorem Nat.minFac_mem_primeFactors {n : ℕ} (hn : 1 < n) : n.minFac ∈ n.primeFactors :=
  Nat.mem_primeFactors.2 ⟨Nat.minFac_prime hn.ne', n.minFac_dvd, by omega⟩

open _root_.Nat in
/-- The product of any set of prime factors of `n` divides `n`.
(Tau Ceti: `Nat.prod_dvd_of_subset_primeFactors`) -/
theorem Nat.prod_dvd_of_subset_primeFactors {n : ℕ} {s : Finset ℕ} (h : s ⊆ n.primeFactors) :
    ∏ p ∈ s, p ∣ n :=
  (Finset.prod_dvd_prod_of_subset _ _ id h).trans (prod_primeFactors_dvd n)

open _root_.Nat in
/-- Being coprime to `L` depends only on the prime factors of `L`.
(Tau Ceti: `Nat.coprime_prod_primeFactors_right_iff`) -/
theorem Nat.coprime_prod_primeFactors_right_iff {n L : ℕ} (hL : L ≠ 0) :
    Coprime n (∏ p ∈ L.primeFactors, p) ↔ Coprime n L :=
  ⟨fun h => (h.pow_right L).coprime_dvd_right (dvd_prod_primeFactors_pow_self hL),
    fun h => h.coprime_dvd_right (prod_primeFactors_dvd L)⟩

open _root_.Nat in
/-- Being coprime to `L` depends only on the prime factors of `L`, with `L` on the left.
(Tau Ceti: `Nat.coprime_prod_primeFactors_left_iff`) -/
theorem Nat.coprime_prod_primeFactors_left_iff {n L : ℕ} (hL : L ≠ 0) :
    Coprime (∏ p ∈ L.primeFactors, p) n ↔ Coprime L n := by
  rw [coprime_comm, coprime_prod_primeFactors_right_iff hL, coprime_comm]

/-- Removing the smallest prime factor makes a number smaller.
(Tau Ceti: `Nat.ordCompl_minFac_lt`) -/
theorem Nat.ordCompl_minFac_lt {n : ℕ} (hn : 1 < n) : ordCompl[n.minFac] n < n :=
  Nat.div_lt_self (by omega) (Nat.one_lt_pow
    ((Nat.minFac_prime hn.ne').factorization_pos_of_dvd (by omega) n.minFac_dvd).ne'
    (Nat.minFac_prime hn.ne').one_lt)

open _root_.Nat in
/-- Removing the `p`-part of `n` removes `p` from the prime factors.
(Tau Ceti: `Nat.primeFactors_ordCompl`) -/
theorem Nat.primeFactors_ordCompl (n p : ℕ) :
    (ordCompl[p] n).primeFactors = n.primeFactors.erase p := by
  rw [← support_factorization, factorization_ordCompl, Finsupp.support_erase,
    support_factorization]

open _root_.Nat in
/-- A quotient `m / n`, without the part of `n` that is prime to `p`.
(Tau Ceti: `Nat.div_mul_ordCompl_of_dvd`) -/
theorem Nat.div_mul_ordCompl_of_dvd {m n : ℕ} (p : ℕ) (h : n ∣ m) :
    m / n * ordCompl[p] n = ordCompl[p] m * p ^ (m.factorization p - n.factorization p) := by
  have h_zero : 0 / n * ordCompl[p] n = ordCompl[p] 0 * p ^ ((0 : ℕ).factorization p - n.factorization p) := by
    simp
  have h_ne_zero (hm : m ≠ 0) : n ≠ 0 := ne_zero_of_dvd_ne_zero hm h
  have h_factorization_le (hm : m ≠ 0) : n.factorization p ≤ m.factorization p := (factorization_le_iff_dvd (h_ne_zero hm) hm).2 h p
  have h_mul_ordProj (hm : m ≠ 0) : m / n * ordCompl[p] n * ordProj[p] n = ordCompl[p] m * p ^ (m.factorization p - n.factorization p) * ordProj[p] n := by
    rw [mul_assoc, mul_comm (ordCompl[p] n), ordProj_mul_ordCompl_eq_self, Nat.div_mul_cancel h,
      mul_assoc, ← pow_add, Nat.sub_add_cancel (h_factorization_le hm), mul_comm, ordProj_mul_ordCompl_eq_self]
  have h_of_ne_zero (hm : m ≠ 0) : m / n * ordCompl[p] n = ordCompl[p] m * p ^ (m.factorization p - n.factorization p) :=
    Nat.eq_of_mul_eq_mul_right (ordProj_pos n p) (h_mul_ordProj hm)
  show m / n * ordCompl[p] n = ordCompl[p] m * p ^ (m.factorization p - n.factorization p)
  rcases eq_or_ne m 0 with rfl | hm
  · exact h_zero
  · exact h_of_ne_zero hm

/-- The powers of a prime `p` are the numbers that no other prime divides.
(Tau Ceti: `Nat.Prime.forall_prime_ne_not_dvd_iff_exists_pow_eq`) -/
theorem Nat.Prime.forall_prime_ne_not_dvd_iff_exists_pow_eq {p k : ℕ} (hp : p.Prime) :
    (∀ q : ℕ, q.Prime → q ≠ p → ¬ q ∣ k) ↔ ∃ n : ℕ, p ^ n = k := by
  have h_of_eq_two (hp2 : p = 2) : ∃ q : ℕ, q.Prime ∧ q ≠ p := ⟨3, Nat.prime_three, by omega⟩
  have h_of_ne_two (hp2 : p ≠ 2) : ∃ q : ℕ, q.Prime ∧ q ≠ p := ⟨2, Nat.prime_two, hp2.symm⟩
  have h_exists_prime_ne : ∃ q : ℕ, q.Prime ∧ q ≠ p := by
    by_cases hp2 : p = 2
    · exact h_of_eq_two hp2
    · exact h_of_ne_two hp2
  have h_ne_zero (h : ∀ q : ℕ, q.Prime → q ≠ p → ¬q ∣ k) : k ≠ 0 := by
    rintro rfl
    obtain ⟨q, hq, hqp⟩ := h_exists_prime_ne
    exact h q hq hqp (dvd_zero q)
  have h_eq (h : ∀ q : ℕ, q.Prime → q ≠ p → ¬q ∣ k) (q : ℕ) (hq : q.Prime) (hqk : q ∣ k) : q = p :=
    not_not.1 fun hqp => h q hq hqp hqk
  have h_exists_pow_eq (h : ∀ q : ℕ, q.Prime → q ≠ p → ¬q ∣ k) : ∃ n : ℕ, p ^ n = k :=
    ⟨_, (Nat.eq_prime_pow_of_unique_prime_dvd (h_ne_zero h) fun {q} hq hqk => h_eq h q hq hqk).symm⟩
  show (∀ q : ℕ, q.Prime → q ≠ p → ¬q ∣ k) ↔ ∃ n : ℕ, p ^ n = k
  exact ⟨h_exists_pow_eq, fun ⟨n, hn⟩ q hq hqp hqd => hqp (Nat.prime_eq_prime_of_dvd_pow hq hp (hn ▸ hqd))⟩

/-- Unique factorization: a product of powers of distinct primes determines the exponents.
(Tau Ceti: `finsuppProd_prime_pow_injective`) -/
theorem Nat.finsuppProd_prime_pow_injective {ι : Type*} {p : ι → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p) :
    Function.Injective fun d : ι →₀ ℕ => d.prod fun i k => p i ^ k := by
  classical
  intro d₁ d₂ h
  have hmap (d : ι →₀ ℕ) : (d.prod fun i k => p i ^ k).factorization = d.mapDomain p := by
    rw [← Finsupp.prod_mapDomain_index_inj hinj]
    exact Nat.factorization_prod_pow_eq_self fun q hq => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
      exact hp i
  show d₁ = d₂
  exact Finsupp.mapDomain_injective hinj
    ((hmap d₁).symm.trans ((congrArg Nat.factorization h).trans (hmap d₂)))

/-- The greatest common divisor, by splitting off the powers of `p`.
(Tau Ceti: `Nat.gcd_eq_gcd_ordCompl_mul_pow_min`) -/
theorem Nat.gcd_eq_gcd_ordCompl_mul_pow_min {p m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) :
    Nat.gcd m n = Nat.gcd (ordCompl[p] m) (ordCompl[p] n) *
      p ^ min (m.factorization p) (n.factorization p) := by
  have hm_eq : m = p ^ m.factorization p * ordCompl[p] m := (Nat.ordProj_mul_ordCompl_eq_self m p).symm
  have hn_eq : n = p ^ n.factorization p * ordCompl[p] n := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have h_of_prime (hp : Nat.Prime p) :
      Nat.gcd m n = Nat.gcd (ordCompl[p] m) (ordCompl[p] n) * p ^ min (m.factorization p) (n.factorization p) := by
    conv_lhs => rw [hm_eq, hn_eq]
    exact gcd_pow_mul_pow_mul hp (Nat.not_dvd_ordCompl hp hm) (Nat.not_dvd_ordCompl hp hn)
  have h_of_not_prime (hp : ¬Nat.Prime p) :
      Nat.gcd m n = Nat.gcd (ordCompl[p] m) (ordCompl[p] n) * p ^ min (m.factorization p) (n.factorization p) := by
    simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  show Nat.gcd m n = Nat.gcd (ordCompl[p] m) (ordCompl[p] n) * p ^ min (m.factorization p) (n.factorization p)
  by_cases hp : p.Prime
  · exact h_of_prime hp
  · exact h_of_not_prime hp

/-- A further factor `p` in `c` does not change `n.gcd c`, if `c` has as many as `n` already.
(Tau Ceti: `Nat.gcd_mul_prime_eq_of_factorization_le`) -/
theorem Nat.gcd_mul_prime_eq_of_factorization_le {n c p : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hc : c ≠ 0) (h : n.factorization p ≤ c.factorization p) : n.gcd (c * p) = n.gcd c := by
  have h_min_self (q : ℕ) (h : n.factorization q ≤ c.factorization q) :
      min (n.factorization q) (c.factorization q + (Finsupp.single q 1) q) = min (n.factorization q) (c.factorization q) := by
    simp only [Finsupp.single_eq_same]
    omega
  have h_min_of_ne (q : ℕ) (hq : q ≠ p) :
      min (n.factorization q) (c.factorization q + (Finsupp.single p 1) q) = min (n.factorization q) (c.factorization q) := by
    simp [Finsupp.single_eq_of_ne hq]
  show n.gcd (c * p) = n.gcd c
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hn) (Nat.gcd_ne_zero_left hn)
  intro q
  rw [Nat.factorization_gcd hn (mul_ne_zero hc hp.ne_zero), Nat.factorization_gcd hn hc,
    Nat.factorization_mul hc hp.ne_zero, hp.factorization]
  simp only [Finsupp.inf_apply, Finsupp.add_apply]
  rcases eq_or_ne q p with rfl | hq
  · exact h_min_self q h
  · exact h_min_of_ne q hq

open _root_.Nat in
/-- For divisors `f` and `d` of `h`, when `f * d` divides `h`, prime by prime.
(Tau Ceti: `Nat.mul_dvd_iff_forall_not_pow_dvd`) -/
theorem Nat.mul_dvd_iff_forall_not_pow_dvd {f d h : ℕ} (hh : h ≠ 0) (hf : f ∣ h) (hd : d ∣ h) :
    f * d ∣ h ↔
      ∀ p ∈ f.primeFactors, ¬p ^ (h.factorization p - f.factorization p + 1) ∣ d := by
  have hf0 := ne_zero_of_dvd_ne_zero hh hf
  have hd0 := ne_zero_of_dvd_ne_zero hh hd
  have hfh (p : ℕ) : f.factorization p ≤ h.factorization p := (factorization_le_iff_dvd hf0 hh).2 hf p
  have h_iff_of_mem (p : ℕ) (hfh : f.factorization p ≤ h.factorization p) (hp : p ∈ f.primeFactors) :
      (f.factorization + d.factorization) p ≤ h.factorization p ↔ p ∈ f.primeFactors →
        ¬p ^ (h.factorization p - f.factorization p + 1) ∣ d := by
    rw [(prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hd0]
    simp only [Finsupp.coe_add, Pi.add_apply, hp, forall_const]
    omega
  have h_factorization_eq_zero (p : ℕ) (hp : p ∉ f.primeFactors) : f.factorization p = 0 := by
    rwa [← Finsupp.notMem_support_iff, support_factorization]
  have h_iff_of_notMem (p : ℕ) (hp : p ∉ f.primeFactors) :
      (f.factorization + d.factorization) p ≤ h.factorization p ↔ p ∈ f.primeFactors →
        ¬p ^ (h.factorization p - f.factorization p + 1) ∣ d := by
    simpa [hp, h_factorization_eq_zero p hp] using (factorization_le_iff_dvd hd0 hh).2 hd p
  have h_iff (p : ℕ) (hfh : f.factorization p ≤ h.factorization p) :
      (f.factorization + d.factorization) p ≤ h.factorization p ↔ p ∈ f.primeFactors →
        ¬p ^ (h.factorization p - f.factorization p + 1) ∣ d := by
    by_cases hp : p ∈ f.primeFactors
    · exact h_iff_of_mem p hfh hp
    · exact h_iff_of_notMem p hp
  show f * d ∣ h ↔ ∀ p ∈ f.primeFactors, ¬p ^ (h.factorization p - f.factorization p + 1) ∣ d
  rw [← factorization_le_iff_dvd (mul_ne_zero hf0 hd0) hh, Nat.factorization_mul hf0 hd0,
    Finsupp.le_def]
  refine forall_congr' fun p => ?_
  exact h_iff p (hfh p)

open _root_.Nat in
/-- A prime factor of `f` that divides `h` leaves room for one more power than the difference of the exponents.
(Tau Ceti: `Nat.pow_factorization_sub_factorization_add_one_dvd`) -/
theorem Nat.pow_factorization_sub_factorization_add_one_dvd {f h p : ℕ}
    (hp : p ∈ f.primeFactors) (hph : p ∣ h) :
    p ^ (h.factorization p - f.factorization p + 1) ∣ h := by
  have hprime : Nat.Prime p := prime_of_mem_primeFactors hp
  have h_factorization_ne_zero : f.factorization p ≠ 0 := by
    rwa [← Finsupp.mem_support_iff, support_factorization]
  have h_factorization_pos_of_ne_zero (hh : h ≠ 0) : 0 < h.factorization p := hprime.factorization_pos_of_dvd hh hph
  have h_of_ne_zero (hh : h ≠ 0) : p ^ (h.factorization p - f.factorization p + 1) ∣ h := by
    rw [hprime.pow_dvd_iff_le_factorization hh]
    omega
  show p ^ (h.factorization p - f.factorization p + 1) ∣ h
  rcases eq_or_ne h 0 with rfl | hh
  · exact dvd_zero _
  exact h_of_ne_zero hh

open _root_.Nat _root_.Finset in
/-- If `n` divides the exponents of `m` at all primes outside `S`, then `m` is an `n`-th power up to a factor from `S`.
(Tau Ceti: `Nat.exists_dvd_and_eq_mul_pow_of_dvd_factorization`) -/
theorem Nat.exists_dvd_and_eq_mul_pow_of_dvd_factorization {m n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (h : ∀ p ∉ S, n ∣ m.factorization p) :
    ∃ a u : ℕ, a ∣ (∏ p ∈ S, p) ^ (n - 1) ∧ m = a * u ^ n := by
  set f := m.factorization
  have h_dvd : ∏ p ∈ S, p ^ (f p % n) ∣ (∏ p ∈ S, p) ^ (n - 1) := by
    rw [← prod_pow]
    exact prod_dvd_prod_of_dvd _ _ fun p _ =>
      pow_dvd_pow p (le_sub_one_of_lt (mod_lt _ (pos_of_ne_zero hn)))
  have h_pow_mod_of_notMem_primeFactors : ∀ x ∈ S ∪ m.primeFactors, x ∉ m.primeFactors → x ^ (f x % n) = 1 := by
    intro p _ hp
    rw [Finsupp.notMem_support_iff.mp hp, zero_mod, pow_zero]
  have h_pow_mod_of_notMem : ∀ x ∈ S ∪ m.primeFactors, x ∉ S → x ^ (f x % n) = 1 := by
    intro p _ hp
    rw [mod_eq_zero_of_dvd (h p hp), pow_zero]
  have h_prod : ∏ p ∈ S, p ^ (f p % n) = ∏ p ∈ m.primeFactors, p ^ (f p % n) := by
    rw [prod_subset subset_union_left (s₂ := S ∪ m.primeFactors),
      prod_subset subset_union_right (s₂ := S ∪ m.primeFactors)]
    · exact h_pow_mod_of_notMem_primeFactors
    · exact h_pow_mod_of_notMem
  have h_eq_mul_pow (hm : m ≠ 0) : m = (∏ p ∈ S, p ^ (f p % n)) * (∏ p ∈ m.primeFactors, p ^ (f p / n)) ^ n := by
    conv_lhs => rw [← prod_factorization_pow_eq_self hm]
    rw [h_prod, Finsupp.prod, ← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [← pow_mul, ← pow_add, mod_add_div']
  have h_zero : ∃ a u : ℕ, a ∣ (∏ p ∈ S, p) ^ (n - 1) ∧ 0 = a * u ^ n := ⟨1, 0, one_dvd _, by simp [hn]⟩
  have h_of_ne_zero (hm : m ≠ 0) : ∃ a u : ℕ, a ∣ (∏ p ∈ S, p) ^ (n - 1) ∧ m = a * u ^ n := ⟨_, _, h_dvd, h_eq_mul_pow hm⟩
  show ∃ a u : ℕ, a ∣ (∏ p ∈ S, p) ^ (n - 1) ∧ m = a * u ^ n
  rcases eq_or_ne m 0 with rfl | hm
  · exact h_zero
  · exact h_of_ne_zero hm

/-- If `P * Q` is an `n`-th power and the common prime factors lie in `S`, then `P` is an `n`-th power up to a factor from `S`.
(Tau Ceti: `Int.exists_dvd_and_eq_mul_pow_of_mul_eq_pow`) -/
theorem Int.exists_dvd_and_eq_mul_pow_of_mul_eq_pow {n : ℕ} {S : Finset ℕ} {P Q y : ℤ} (hn : n ≠ 0)
    (h : P * Q = y ^ n) (hS : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ P → (p : ℤ) ∣ Q → p ∈ S) :
    ∃ a u : ℤ, a ∣ (∏ p ∈ S, (p : ℤ)) ^ (n - 1) ∧ P = a * u ^ n := by
  have h_prime (p : ℕ) (hp : P.natAbs.factorization p ≠ 0) : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.2 hp)
  have h_dvd_left (p : ℕ) (hp : P.natAbs.factorization p ≠ 0) : (p : ℤ) ∣ P := Int.natCast_dvd.2 (Nat.dvd_of_factorization_pos hp)
  have h_not_dvd_right (p : ℕ) (hpS : p ∉ S) (hp : P.natAbs.factorization p ≠ 0) : ¬(p : ℤ) ∣ Q :=
    fun hpQ => hpS (hS p (h_prime p hp) (h_dvd_left p hp) hpQ)
  have h_left_ne_zero (p : ℕ) (hp : P.natAbs.factorization p ≠ 0) : P ≠ 0 := by
    rintro rfl
    simp at hp
  have h_right_ne_zero (p : ℕ) (hpQ : ¬(p : ℤ) ∣ Q) : Q ≠ 0 := by
    rintro rfl
    exact hpQ (dvd_zero _)
  have h_factorization_right (p : ℕ) (hpQ : ¬(p : ℤ) ∣ Q) : Q.natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hp => hpQ (Int.natCast_dvd.2 hp)
  have h_mul_eq : P.natAbs * Q.natAbs = y.natAbs ^ n := by
    rw [← Int.natAbs_mul, h, Int.natAbs_pow]
  have h_factorization_left (p : ℕ) (hP : P ≠ 0) (hpQ : ¬(p : ℤ) ∣ Q) : P.natAbs.factorization p = n * y.natAbs.factorization p :=
    calc P.natAbs.factorization p = (P.natAbs * Q.natAbs).factorization p := by
          rw [Nat.factorization_mul (Int.natAbs_ne_zero.2 hP) (Int.natAbs_ne_zero.2 (h_right_ne_zero p hpQ)),
            Finsupp.add_apply, h_factorization_right p hpQ, add_zero]
      _ = n * y.natAbs.factorization p := by
          rw [h_mul_eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have h_dvd_of_eq_zero (p : ℕ) (hp : P.natAbs.factorization p = 0) : n ∣ P.natAbs.factorization p := hp ▸ dvd_zero n
  have h_dvd_of_ne_zero (p : ℕ) (hpS : p ∉ S) (hp : P.natAbs.factorization p ≠ 0) : n ∣ P.natAbs.factorization p :=
    ⟨_, h_factorization_left p (h_left_ne_zero p hp) (h_not_dvd_right p hpS hp)⟩
  have h_dvd_factorization (p : ℕ) (hpS : p ∉ S) : n ∣ P.natAbs.factorization p := by
    by_cases hp : P.natAbs.factorization p = 0
    · exact h_dvd_of_eq_zero p hp
    · exact h_dvd_of_ne_zero p hpS hp
  have h_cast_dvd (a : ℕ) (ha : a ∣ (∏ p ∈ S, p) ^ (n - 1)) : (a : ℤ) ∣ (∏ p ∈ S, (p : ℤ)) ^ (n - 1) := by
    simpa only [Nat.cast_pow, Nat.cast_prod] using Int.natCast_dvd_natCast.2 ha
  have h_of_eq (a u : ℕ) (ha : a ∣ (∏ p ∈ S, p) ^ (n - 1)) (hau : P.natAbs = a * u ^ n) (hP : P = P.natAbs) :
      ∃ a u : ℤ, a ∣ (∏ p ∈ S, (p : ℤ)) ^ (n - 1) ∧ P = a * u ^ n :=
    ⟨a, u, h_cast_dvd a ha, by rw [hP, hau, Nat.cast_mul, Nat.cast_pow]⟩
  have h_of_eq_neg (a u : ℕ) (ha : a ∣ (∏ p ∈ S, p) ^ (n - 1)) (hau : P.natAbs = a * u ^ n) (hP : P = -P.natAbs) :
      ∃ a u : ℤ, a ∣ (∏ p ∈ S, (p : ℤ)) ^ (n - 1) ∧ P = a * u ^ n :=
    ⟨-a, u, neg_dvd.2 (h_cast_dvd a ha), by rw [hP, hau, Nat.cast_mul, Nat.cast_pow, neg_mul]⟩
  have h_exists (a u : ℕ) (ha : a ∣ (∏ p ∈ S, p) ^ (n - 1)) (hau : P.natAbs = a * u ^ n) :
      ∃ a u : ℤ, a ∣ (∏ p ∈ S, (p : ℤ)) ^ (n - 1) ∧ P = a * u ^ n := by
    rcases Int.natAbs_eq P with hP | hP
    · exact h_of_eq a u ha hau hP
    · exact h_of_eq_neg a u ha hau hP
  show ∃ a u : ℤ, a ∣ (∏ p ∈ S, (p : ℤ)) ^ (n - 1) ∧ P = a * u ^ n
  obtain ⟨a, u, ha, hau⟩ := Nat.exists_dvd_and_eq_mul_pow_of_dvd_factorization hn h_dvd_factorization
  exact h_exists a u ha hau

end Paclib
