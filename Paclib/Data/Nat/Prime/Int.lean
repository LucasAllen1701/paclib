/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Prime.Int`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- A prime that is not a unit in `R` divides an integer in `R` exactly if it does so in `ℤ`.
(Tau Ceti: `Nat.Prime.dvd_intCast_iff`) -/
theorem Nat.Prime.natCast_dvd_intCast_iff {p : ℕ} (hp : p.Prime) {R : Type*} [CommRing R]
    (hu : ¬ IsUnit (p : R)) (x : ℤ) : (p : R) ∣ (x : R) ↔ (p : ℤ) ∣ x := by
  have hcop (hpx : ¬↑p ∣ x) : IsCoprime ((p : ℤ) : R) (x : R) :=
    ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hpx).intCast
  show (p : R) ∣ (x : R) ↔ (p : ℤ) ∣ x
  refine ⟨fun h => not_not.1 fun hpx => hu ?_, fun h => by simpa using map_dvd (Int.castRingHom R) h⟩
  exact (hcop hpx).isUnit_of_dvd' (by simp) h

/-- The same for the powers of a prime that is regular in `R`.
(Tau Ceti: `Nat.Prime.pow_dvd_intCast_iff`) -/
theorem Nat.Prime.natCast_pow_dvd_intCast_iff {p : ℕ} (hp : p.Prime) {R : Type*} [CommRing R]
    (h₀ : IsRegular (p : R)) (hu : ¬ IsUnit (p : R)) (n : ℕ) (x : ℤ) :
    (p : R) ^ n ∣ (x : R) ↔ (p : ℤ) ^ n ∣ x := by
  have h_zero (x : ℤ) : (p : ℤ) ^ 0 ∣ x := by
    simp
  have h_natCast_dvd (n : ℕ) (y : ℤ) (h : (p : R) ^ (n + 1) ∣ (↑((p : ℤ) ^ n * y) : R)) : ↑p ∣ y := by
    rwa [pow_succ, Int.cast_mul, Int.cast_pow, Int.cast_natCast, (h₀.left.pow n).dvd_cancel_left,
      Paclib.Nat.Prime.natCast_dvd_intCast_iff hp hu] at h
  have h_succ (n : ℕ) (ih : ∀ (x : ℤ), (p : R) ^ n ∣ (x : R) → (p : ℤ) ^ n ∣ x) (x : ℤ) (h : (p : R) ^ (n + 1) ∣ (x : R)) :
      (p : ℤ) ^ (n + 1) ∣ x := by
    obtain ⟨y, rfl⟩ := ih x ((pow_dvd_pow _ n.le_succ).trans h)
    exact pow_succ (p : ℤ) n ▸ mul_dvd_mul_left _ (h_natCast_dvd n y h)
  show (p : R) ^ n ∣ (x : R) ↔ (p : ℤ) ^ n ∣ x
  refine ⟨fun h => ?_, fun h => by simpa using map_dvd (Int.castRingHom R) h⟩
  induction n generalizing x with
  | zero => exact h_zero x
  | succ n ih => exact h_succ n ih x h

end Paclib
