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
  refine Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.ordProj_dvd N p) fun h => ?_
  by_cases hp : p.Prime
  · exact hpq (Nat.prime_eq_prime_of_dvd_pow hq hp h).symm
  · rw [Nat.factorization_eq_zero_of_not_prime N hp, pow_zero] at h
    exact hq.ne_one (Nat.dvd_one.1 h)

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
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hn : n ≠ 0 := ne_zero_of_dvd_ne_zero hm h
  have hle : n.factorization p ≤ m.factorization p := (factorization_le_iff_dvd hn hm).2 h p
  refine Nat.eq_of_mul_eq_mul_right (ordProj_pos n p) ?_
  rw [mul_assoc, mul_comm (ordCompl[p] n), ordProj_mul_ordCompl_eq_self, Nat.div_mul_cancel h,
    mul_assoc, ← pow_add, Nat.sub_add_cancel hle, mul_comm, ordProj_mul_ordCompl_eq_self]

/-- The powers of a prime `p` are the numbers that no other prime divides.
(Tau Ceti: `Nat.Prime.forall_prime_ne_not_dvd_iff_exists_pow_eq`) -/
theorem Nat.Prime.forall_prime_ne_not_dvd_iff_exists_pow_eq {p k : ℕ} (hp : p.Prime) :
    (∀ q : ℕ, q.Prime → q ≠ p → ¬ q ∣ k) ↔ ∃ n : ℕ, p ^ n = k := by
  refine ⟨fun hno => ?_, fun ⟨n, hn⟩ q hq hqp hqd =>
    hqp (Nat.prime_eq_prime_of_dvd_pow hq hp (hn ▸ hqd))⟩
  rcases eq_or_ne k 0 with rfl | hk
  · by_cases hp2 : p = 2
    · exact (hno 3 Nat.prime_three (by omega) (dvd_zero 3)).elim
    · exact (hno 2 Nat.prime_two (Ne.symm hp2) (dvd_zero 2)).elim
  · exact ⟨_, (Nat.eq_prime_pow_of_unique_prime_dvd hk fun {q} hq hqk => by
      by_contra hqp
      exact hno q hq hqp hqk).symm⟩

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
  exact Finsupp.mapDomain_injective hinj
    ((hmap d₁).symm.trans ((congrArg Nat.factorization h).trans (hmap d₂)))

/-- The greatest common divisor, by splitting off the powers of `p`.
(Tau Ceti: `Nat.gcd_eq_gcd_ordCompl_mul_pow_min`) -/
theorem Nat.gcd_eq_gcd_ordCompl_mul_pow_min {p m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) :
    Nat.gcd m n = Nat.gcd (ordCompl[p] m) (ordCompl[p] n) *
      p ^ min (m.factorization p) (n.factorization p) := by
  by_cases hp : p.Prime
  · have hm_eq : m = p ^ m.factorization p * ordCompl[p] m :=
      (Nat.ordProj_mul_ordCompl_eq_self m p).symm
    have hn_eq : n = p ^ n.factorization p * ordCompl[p] n :=
      (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    conv_lhs => rw [hm_eq, hn_eq]
    exact gcd_pow_mul_pow_mul hp (Nat.not_dvd_ordCompl hp hm) (Nat.not_dvd_ordCompl hp hn)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- A further factor `p` in `c` does not change `n.gcd c`, if `c` has as many as `n` already.
(Tau Ceti: `Nat.gcd_mul_prime_eq_of_factorization_le`) -/
theorem Nat.gcd_mul_prime_eq_of_factorization_le {n c p : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hc : c ≠ 0) (h : n.factorization p ≤ c.factorization p) : n.gcd (c * p) = n.gcd c := by
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hn) (Nat.gcd_ne_zero_left hn)
  intro q
  rw [Nat.factorization_gcd hn (mul_ne_zero hc hp.ne_zero), Nat.factorization_gcd hn hc,
    Nat.factorization_mul hc hp.ne_zero, hp.factorization]
  simp only [Finsupp.inf_apply, Finsupp.add_apply]
  rcases eq_or_ne q p with rfl | hq
  · simp only [Finsupp.single_eq_same]
    omega
  · simp [Finsupp.single_eq_of_ne hq]

open _root_.Nat in
/-- For divisors `f` and `d` of `h`, when `f * d` divides `h`, prime by prime.
(Tau Ceti: `Nat.mul_dvd_iff_forall_not_pow_dvd`) -/
theorem Nat.mul_dvd_iff_forall_not_pow_dvd {f d h : ℕ} (hh : h ≠ 0) (hf : f ∣ h) (hd : d ∣ h) :
    f * d ∣ h ↔
      ∀ p ∈ f.primeFactors, ¬p ^ (h.factorization p - f.factorization p + 1) ∣ d := by
  have hf0 := ne_zero_of_dvd_ne_zero hh hf
  have hd0 := ne_zero_of_dvd_ne_zero hh hd
  rw [← factorization_le_iff_dvd (mul_ne_zero hf0 hd0) hh, Nat.factorization_mul hf0 hd0,
    Finsupp.le_def]
  refine forall_congr' fun p => ?_
  have hfh := (factorization_le_iff_dvd hf0 hh).2 hf p
  by_cases hp : p ∈ f.primeFactors
  · rw [(prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hd0]
    simp only [Finsupp.coe_add, Pi.add_apply, hp, forall_const]
    omega
  · have : f.factorization p = 0 := by rwa [← Finsupp.notMem_support_iff, support_factorization]
    simpa [hp, this] using (factorization_le_iff_dvd hd0 hh).2 hd p

open _root_.Nat in
/-- A prime factor of `f` that divides `h` leaves room for one more power than the difference of the exponents.
(Tau Ceti: `Nat.pow_factorization_sub_factorization_add_one_dvd`) -/
theorem Nat.pow_factorization_sub_factorization_add_one_dvd {f h p : ℕ}
    (hp : p ∈ f.primeFactors) (hph : p ∣ h) :
    p ^ (h.factorization p - f.factorization p + 1) ∣ h := by
  rcases eq_or_ne h 0 with rfl | hh
  · exact dvd_zero _
  have hprime := prime_of_mem_primeFactors hp
  have : f.factorization p ≠ 0 := by rwa [← Finsupp.mem_support_iff, support_factorization]
  have := hprime.factorization_pos_of_dvd hh hph
  rw [hprime.pow_dvd_iff_le_factorization hh]
  omega

open _root_.Nat _root_.Finset in
/-- If `n` divides the exponents of `m` at all primes outside `S`, then `m` is an `n`-th power up to a factor from `S`.
(Tau Ceti: `Nat.exists_dvd_and_eq_mul_pow_of_dvd_factorization`) -/
theorem Nat.exists_dvd_and_eq_mul_pow_of_dvd_factorization {m n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (h : ∀ p ∉ S, n ∣ m.factorization p) :
    ∃ a u : ℕ, a ∣ (∏ p ∈ S, p) ^ (n - 1) ∧ m = a * u ^ n := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨1, 0, one_dvd _, by simp [hn]⟩
  set f := m.factorization
  refine ⟨∏ p ∈ S, p ^ (f p % n), ∏ p ∈ m.primeFactors, p ^ (f p / n), ?_, ?_⟩
  · rw [← prod_pow]
    exact prod_dvd_prod_of_dvd _ _ fun p _ =>
      pow_dvd_pow p (le_sub_one_of_lt (mod_lt _ (pos_of_ne_zero hn)))
  · -- Both products over `S` and over the prime factors of `m` agree with the product over
    have hS : ∏ p ∈ S, p ^ (f p % n) = ∏ p ∈ m.primeFactors, p ^ (f p % n) := by
      rw [prod_subset subset_union_left (s₂ := S ∪ m.primeFactors),
        prod_subset subset_union_right (s₂ := S ∪ m.primeFactors)]
      · intro p _ hp
        rw [Finsupp.notMem_support_iff.mp hp, zero_mod, pow_zero]
      · intro p _ hp
        rw [mod_eq_zero_of_dvd (h p hp), pow_zero]
    conv_lhs => rw [← prod_factorization_pow_eq_self hm]
    rw [hS, Finsupp.prod, ← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [← pow_mul, ← pow_add, mod_add_div']

/-- If `P * Q` is an `n`-th power and the common prime factors lie in `S`, then `P` is an `n`-th power up to a factor from `S`.
(Tau Ceti: `Int.exists_dvd_and_eq_mul_pow_of_mul_eq_pow`) -/
theorem Int.exists_dvd_and_eq_mul_pow_of_mul_eq_pow {n : ℕ} {S : Finset ℕ} {P Q y : ℤ} (hn : n ≠ 0)
    (h : P * Q = y ^ n) (hS : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ P → (p : ℤ) ∣ Q → p ∈ S) :
    ∃ a u : ℤ, a ∣ (∏ p ∈ S, (p : ℤ)) ^ (n - 1) ∧ P = a * u ^ n := by
  have hfac : ∀ p ∉ S, n ∣ P.natAbs.factorization p := by
    intro p hpS
    by_contra hdvd
    have hP : P.natAbs.factorization p ≠ 0 := fun h0 => hdvd (h0 ▸ dvd_zero n)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hP)
    have hpP : (p : ℤ) ∣ P := Int.natCast_dvd.mpr (Nat.dvd_of_factorization_pos hP)
    have hP0 : P ≠ 0 := by rintro rfl; simp at hP
    have hQ : Q.natAbs.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hpQ => hpS (hS p hp hpP (Int.natCast_dvd.mpr hpQ))
    have hQ0 : Q ≠ 0 := by rintro rfl; exact hpS (hS p hp hpP (dvd_zero _))
    have hPQ := congrArg (fun k : ℕ => k.factorization p) (congrArg Int.natAbs h)
    simp only [Int.natAbs_mul, Int.natAbs_pow] at hPQ
    rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hP0) (Int.natAbs_ne_zero.mpr hQ0),
      Nat.factorization_pow, Finsupp.add_apply, hQ, add_zero, Finsupp.smul_apply,
      smul_eq_mul] at hPQ
    exact hdvd (hPQ ▸ dvd_mul_right n _)
  obtain ⟨a, u, ha, hau⟩ := Nat.exists_dvd_and_eq_mul_pow_of_dvd_factorization hn hfac
  have ha' : (a : ℤ) ∣ (∏ p ∈ S, (p : ℤ)) ^ (n - 1) := by
    simpa only [Nat.cast_pow, Nat.cast_prod] using Int.natCast_dvd_natCast.mpr ha
  rcases Int.natAbs_eq P with hP | hP
  · exact ⟨a, u, ha', by rw [hP, hau, Nat.cast_mul, Nat.cast_pow]⟩
  · exact ⟨-a, u, neg_dvd.mpr ha', by rw [hP, hau, Nat.cast_mul, Nat.cast_pow, neg_mul]⟩

end Paclib
