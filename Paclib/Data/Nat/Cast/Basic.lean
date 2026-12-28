/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Cast.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- The remainder as a difference, in any ring. The ring need not be associative.
(Tau Ceti: `Nat.cast_mod_eq_sub_mul_div`) -/
theorem Nat.cast_mod_eq_sub_mul_div {R : Type*} [NonAssocRing R] (n c : ℕ) :
    ((n % c : ℕ) : R) = n - c * (n / c : ℕ) := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]

/-- Where only `0` has an additive inverse and `1 ≠ 0`, a natural number is zero only if it is `0`.
(Tau Ceti: `natCast_eq_zero_iff`) -/
theorem Nat.cast_eq_zero_iff_of_subsingleton_addUnits {R : Type*} [AddMonoidWithOne R] [Subsingleton (AddUnits R)]
    [NeZero (1 : R)] {n : ℕ} : (n : R) = 0 ↔ n = 0 := by
  have h_cast_add_one (n : ℕ) (h : ((n + 1 : ℕ) : R) = 0) : (n : R) + 1 = 0 := by
    rwa [← Nat.cast_succ]
  have h_one_add_cast (n : ℕ) (h : ((n + 1 : ℕ) : R) = 0) : 1 + (n : R) = 0 := by
    rwa [← Nat.cast_one_add, Nat.add_comm]
  have h_one_eq_zero (n : ℕ) (h : ((n + 1 : ℕ) : R) = 0) : (1 : R) = 0 :=
    congrArg AddUnits.val (Subsingleton.elim (⟨1, n, h_one_add_cast n h, h_cast_add_one n h⟩ : AddUnits R) 0)
  have h_succ (n : ℕ) (h : ((n + 1 : ℕ) : R) = 0) : n + 1 = 0 := absurd (h_one_eq_zero n h) one_ne_zero
  have h_eq_zero (h : (n : R) = 0) : n = 0 := by
    obtain _ | n := n
    · rfl
    · exact h_succ n h
  show (n : R) = 0 ↔ n = 0
  exact ⟨h_eq_zero, fun h => by rw [h, Nat.cast_zero]⟩

/-- If `m` is zero in `R`, so is the factorial of every `k ≥ m`.
(Tau Ceti: `Nat.cast_factorial_eq_zero_of_le`) -/
theorem Nat.cast_factorial_eq_zero_of_le {R : Type*} [Semiring R] {m k : ℕ} (hm : 0 < m) (hmR : (m : R) = 0) (hk : m ≤ k) :
    (k.factorial : R) = 0 := by
  simpa only [hmR, zero_dvd_iff] using
    (Nat.cast_dvd_cast (Nat.dvd_factorial hm hk) : (m : R) ∣ (k.factorial : R))

end Paclib
