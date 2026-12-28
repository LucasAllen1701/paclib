/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Group.Finsupp`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- Division with remainder by `p`, entry by entry.
(Tau Ceti: `Finsupp.nsmul_mapRange_div_add_mapRange_mod`) -/
theorem Finsupp.nsmul_mapRange_div_add_mapRange_mod {σ : Type*} (p : ℕ) (α : σ →₀ ℕ) :
    p • α.mapRange (· / p) (Nat.zero_div p) + α.mapRange (· % p) (Nat.zero_mod p) = α := by
  ext i
  simp [Nat.div_add_mod]

/-- Division with remainder by `p`, entry by entry, is unique.
(Tau Ceti: `Finsupp.nsmul_add_eq_nsmul_add_iff`) -/
theorem Finsupp.nsmul_add_eq_nsmul_add_iff {σ : Type*} (p : ℕ) {μ μ' ν ν' : σ →₀ ℕ} (hν : ∀ i, ν i < p) (hν' : ∀ i, ν' i < p) :
    p • μ + ν = p • μ' + ν' ↔ μ = μ' ∧ ν = ν' := by
  have h_apply (h : p • μ + ν = p • μ' + ν') (i : σ) : p * μ i + ν i = p * μ' i + ν' i := by
    simpa using DFunLike.congr_fun h i
  have h_right (h : p • μ + ν = p • μ' + ν') : ν = ν' := by
    ext i
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (hν i), Nat.mod_eq_of_lt (hν' i)] using
      congrArg (· % p) (h_apply h i)
  have h_mul_apply (h : p • μ + ν = p • μ' + ν') (i : σ) : p * μ i = p * μ' i := by
    simpa [h_right h] using h_apply h i
  have h_left (h : p • μ + ν = p • μ' + ν') : μ = μ' :=
    Finsupp.ext fun i => Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt (hν i)) (h_mul_apply h i)
  show p • μ + ν = p • μ' + ν' ↔ μ = μ' ∧ ν = ν'
  exact ⟨fun h => ⟨h_left h, h_right h⟩, fun h => by rw [h.1, h.2]⟩

open _root_.List in
/-- The value at `a` of the sum of `single k 1` over a list is the number of times that `a` occurs.
(Tau Ceti: `List.sum_map_single_one_apply`) -/
theorem List.sum_map_single_one_apply {α R : Type*} [AddCommMonoidWithOne R] [DecidableEq α] (l : List α) (a : α) :
    (l.map fun k => Finsupp.single k (1 : R)).sum a = l.count a := by
  have h_nil : (([] : List α).map fun k => Finsupp.single k (1 : R)).sum a = ([] : List α).count a := by
    simp
  have h_cons (k : α) (l : List α) (ih : (l.map fun k => Finsupp.single k (1 : R)).sum a = l.count a) :
      ((k :: l).map fun k => Finsupp.single k (1 : R)).sum a = (k :: l).count a := by
    simp only [map_cons, sum_cons, Finsupp.add_apply, ih, count_cons, Finsupp.single_apply]
    split_ifs <;> simp_all [add_comm]
  show (l.map fun k => Finsupp.single k (1 : R)).sum a = l.count a
  induction l with
  | nil => exact h_nil
  | cons k l ih => exact h_cons k l ih

end Paclib
