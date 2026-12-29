/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.
-/
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.OrderOfElement`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.

## From CFSG

The lemmas marked "CFSG" are adapted from AxiomMath's formalization of the classification of finite simple groups, which is under the
Apache 2.0 licence, as paclib is. `docs/cfsg.md` says how they were chosen.
-/

namespace Paclib

/-- (Tau Ceti: `pow_eq_neg_one_of_orderOf_eq_two_mul`) -/
theorem pow_eq_neg_one_of_orderOf_eq {R : Type*} [Ring R] [NoZeroDivisors R] {u : R} {m : ℕ} (hu : orderOf u = 2 * m) (hm : m ≠ 0) : u ^ m = -1 := by
  have h_sq : (u ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, ← hu, pow_orderOf_eq_one]
  have h_ne_one : u ^ m ≠ 1 := pow_ne_one_of_lt_orderOf hm (by omega)
  show u ^ m = -1
  exact (sq_eq_one_iff.1 h_sq).resolve_left h_ne_one

section
variable {G : Type*} [Group G]

open scoped commutatorElement in
/-- If `x` commutes with `⁅x, l⁆` and their orders are coprime, then `x` commutes with `l`. (CFSG:
`GroupTheory.commute_of_commute_commutatorElement`) -/
theorem Commute.of_commute_commutatorElement {x l : G} (h : Commute x ⁅x, l⁆) (hc : (orderOf x).Coprime (orderOf ⁅x, l⁆)) :
    Commute x l := by
  have h_pow : ⁅x, l⁆ ^ orderOf x = 1 := by
    rw [h.commutatorElement_pow_left, pow_orderOf_eq_one, commutatorElement_one_left]
  have h_orderOf : orderOf ⁅x, l⁆ = 1 := hc.symm.eq_one_of_dvd (orderOf_dvd_of_pow_eq_one h_pow)
  show Commute x l
  exact commutatorElement_eq_one_iff_commute.1 (orderOf_eq_one_iff.1 h_orderOf)

/-- Two commuting elements with the same `r`-th power are equal, if `r` is prime to the order of their quotient. -/
theorem Commute.eq_of_pow_eq_pow_of_coprime {u v : G} (h : Commute u v) {r : ℕ} (hr : r.Coprime (orderOf (u⁻¹ * v)))
    (huv : u ^ r = v ^ r) : u = v := by
  have h_pow : (u⁻¹ * v) ^ r = 1 := by rw [h.inv_left.mul_pow, inv_pow, huv, inv_mul_cancel]
  have h_orderOf : orderOf (u⁻¹ * v) = 1 := hr.symm.eq_one_of_dvd (orderOf_dvd_of_pow_eq_one h_pow)
  show u = v
  exact inv_mul_eq_one.1 (orderOf_eq_one_iff.1 h_orderOf)

/-- Two elements with the same `r`-th power that differ by an element of a central subgroup of order prime to `r` are equal. (CFSG:
`GroupTheory.eq_of_mk_eq_of_pow_eq_one_of_coprime`, for elements with `u ^ r = v ^ r = 1`) -/
theorem eq_of_pow_eq_pow_of_inv_mul_mem {Z : Subgroup G} (hZ : Z ≤ Subgroup.center G) {r : ℕ} (hr : r.Coprime (Nat.card Z))
    {u v : G} (huv : u ^ r = v ^ r) (h : u⁻¹ * v ∈ Z) : u = v := by
  have h_commute : Commute u v := by
    simpa using (Commute.refl u).mul_right (_root_.Subgroup.mem_center_iff.1 (hZ h) u : Commute u (u⁻¹ * v))
  show u = v
  exact Commute.eq_of_pow_eq_pow_of_coprime h_commute (hr.coprime_dvd_right (_root_.Subgroup.orderOf_dvd_natCard Z h)) huv

end

end Paclib
