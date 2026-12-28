/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Prime.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- The greatest common divisor splits at a prime `p` that divides neither cofactor.
(Tau Ceti: `Nat.gcd_pow_mul_pow_mul`) -/
theorem Nat.gcd_pow_mul_pow_mul {p a b m' n' : ℕ} (hp : p.Prime) (hm' : ¬p ∣ m')
    (hn' : ¬p ∣ n') :
    Nat.gcd (p ^ a * m') (p ^ b * n') = Nat.gcd m' n' * p ^ min a b := by
  have hpa_m' : Nat.Coprime (p ^ a) m' := (hp.coprime_iff_not_dvd.2 hm').pow_left a
  have hpa_n' : Nat.Coprime (p ^ a) n' := (hp.coprime_iff_not_dvd.2 hn').pow_left a
  have hm'_pb : Nat.Coprime m' (p ^ b) := ((hp.coprime_iff_not_dvd.2 hm').pow_left b).symm
  have h_gcd_pow_pow (h : a ≤ b) : Nat.gcd (p ^ a) (p ^ b) = p ^ min a b := by
    rw [Nat.gcd_eq_left (pow_dvd_pow p h), min_eq_left h]
  have h_gcd_pow (h : b ≤ a) : Nat.gcd (p ^ a) (p ^ b) = p ^ min a b := by
    rw [Nat.gcd_eq_right (pow_dvd_pow p h), min_eq_right h]
  have hgcd_pp : Nat.gcd (p ^ a) (p ^ b) = p ^ min a b := by
    rcases le_total a b with h | h
    · exact h_gcd_pow_pow h
    · exact h_gcd_pow h
  show Nat.gcd (p ^ a * m') (p ^ b * n') = Nat.gcd m' n' * p ^ min a b
  rw [hpa_m'.mul_gcd, Nat.Coprime.gcd_mul_right_cancel_right _ hpa_n'.symm,
    Nat.Coprime.gcd_mul_left_cancel_right _ hm'_pb.symm, hgcd_pp, mul_comm]

/-- If `n` divides `m` but `q * n` does not, their greatest common divisor is `n`.
(Tau Ceti: `Nat.Prime.gcd_mul_eq_of_dvd_of_not_mul_dvd`) -/
theorem Nat.Prime.gcd_mul_eq_of_dvd_of_not_mul_dvd {q n m : ℕ} (hq : q.Prime) (hnm : n ∣ m)
    (hqnm : ¬q * n ∣ m) : Nat.gcd m (q * n) = n := by
  have hqt (t : ℕ) (hqnm : ¬q * n ∣ n * t) : Nat.Coprime t q :=
    Nat.Coprime.symm <| (Nat.Prime.coprime_iff_not_dvd hq).mpr
      fun h => hqnm (by rw [mul_comm q n]; exact mul_dvd_mul_left n h)
  show Nat.gcd m (q * n) = n
  obtain ⟨t, rfl⟩ := hnm
  rw [mul_comm q n, Nat.gcd_mul_left, (hqt t hqnm).gcd_eq_one, mul_one]

/-- If `n` divides `m` but `q * n` does not, their least common multiple is `q * m`.
(Tau Ceti: `Nat.Prime.lcm_mul_eq_of_dvd_of_not_mul_dvd`) -/
theorem Nat.Prime.lcm_mul_eq_of_dvd_of_not_mul_dvd {q n m : ℕ} (hq : q.Prime) (hnm : n ∣ m)
    (hqnm : ¬q * n ∣ m) : Nat.lcm m (q * n) = q * m := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact hqnm (by simpa using hnm)
  have h_gcd_mul_mul_lcm_mul : m.gcd (q * n) * m.lcm (q * n) = m * (q * n) := Nat.gcd_mul_lcm m (q * n)
  have h_mul_lcm_mul : n * m.lcm (q * n) = m * (q * n) := by
    rwa [Paclib.Nat.Prime.gcd_mul_eq_of_dvd_of_not_mul_dvd hq hnm hqnm] at h_gcd_mul_mul_lcm_mul
  show Nat.lcm m (q * n) = q * m
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) ?_
  rw [h_mul_lcm_mul, Nat.mul_left_comm, Nat.mul_comm m, Nat.mul_left_comm]

/-- A prime that divides `a ^ n - b ^ n` and `a * b` divides both `a` and `b`.
(Tau Ceti: `Nat.Prime.dvd_gcd_of_dvd_pow_sub_pow_of_dvd_mul`) -/
theorem Nat.Prime.dvd_gcd_of_dvd_pow_sub_pow_of_dvd_mul {p : ℕ} (hp : p.Prime)
    {a b n : ℕ} (hba : b ≤ a) (hn : 0 < n) (hdiv : p ∣ a ^ n - b ^ n)
    (hmul : p ∣ a * b) : p ∣ a.gcd b := by
  have h_pow_le : b ^ n ≤ a ^ n := Nat.pow_le_pow_left hba n
  have h_dvd_right (ha : p ∣ a) : p ∣ b := hp.dvd_of_dvd_pow ((Nat.dvd_sub_iff_right h_pow_le (ha.pow hn.ne')).1 hdiv)
  have h_dvd_left (hb : p ∣ b) : p ∣ a := hp.dvd_of_dvd_pow ((Nat.dvd_sub_iff_left h_pow_le (hb.pow hn.ne')).1 hdiv)
  have h_of_dvd_left (ha : p ∣ a) : p ∣ a.gcd b := Nat.dvd_gcd ha (h_dvd_right ha)
  have h_of_dvd_right (hb : p ∣ b) : p ∣ a.gcd b := Nat.dvd_gcd (h_dvd_left hb) hb
  show p ∣ a.gcd b
  rcases hp.dvd_mul.1 hmul with ha | hb
  · exact h_of_dvd_left ha
  · exact h_of_dvd_right hb

/-- For coprime `a` and `b`, a prime divisor of `a ^ n - b ^ n` divides neither of them.
(Tau Ceti: `Nat.Coprime.not_dvd_mul_of_dvd_pow_sub_pow`) -/
theorem Nat.Coprime.not_dvd_mul_of_dvd_pow_sub_pow {a b n p : ℕ} (hab : a.Coprime b)
    (hp : p.Prime) (hba : b ≤ a) (hn : 0 < n) (hdiv : p ∣ a ^ n - b ^ n) :
    ¬ p ∣ a * b := by
  intro hmul
  have h_dvd_gcd := Paclib.Nat.Prime.dvd_gcd_of_dvd_pow_sub_pow_of_dvd_mul hp hba hn hdiv hmul
  have h_dvd_one : p ∣ 1 := by
    rwa [hab.gcd_eq_one] at h_dvd_gcd
  show False
  exact hp.not_dvd_one h_dvd_one

end Paclib
