/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.BigOperators.Finsupp.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finsupp in
/-- The value at `a` of the sum of `single (f t) 1` is the size of the fibre of `f` over `a`.
(Tau Ceti: `Finsupp.sum_single_one_apply`, there for a sum over a finite type) -/
theorem Finsupp.sum_single_one_apply {α ι : Type*} [DecidableEq α] (s : Finset ι) (f : ι → α) (a : α) :
    (∑ t ∈ s, single (f t) 1 : α →₀ ℕ) a = (s.filter fun t => f t = a).card := by
  simp [finsetSum_apply, single_apply]

open _root_.Finsupp in
/-- If the sum of a nonnegative function is its value at `a`, the function is zero elsewhere.
(Tau Ceti: `Finsupp.eq_zero_of_sum_eq_apply_of_nonneg`) -/
theorem Finsupp.eq_zero_of_sum_eq_apply_of_nonneg {ι M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedCancelAddMonoid M] {f : ι →₀ M} (hf : 0 ≤ f) {a b : ι}
    (hsum : (f.sum fun _ c => c) = f a) (hba : b ≠ a) : f b = 0 := by
  classical
  have h_add_le : f a + f b ≤ f a + 0 :=
    calc f a + f b
        ≤ ∑ k ∈ insert a (insert b f.support), f k :=
          Finset.add_le_sum (fun i _ => hf i) (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hba.symm
      _ = f.sum fun _ c => c :=
          (sum_of_support_subset f
            (s := insert a (insert b f.support))
            (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
            (fun _ c => c) (fun _ _ => rfl)).symm
      _ = f a + 0 := by rw [hsum, add_zero]
  show f b = 0
  exact le_antisymm (le_of_add_le_add_left h_add_le) (hf b)

/-- A nonnegative function with sum zero is zero.
(Tau Ceti: `Finsupp.eq_zero_of_sum_eq_zero_of_nonneg`) -/
theorem Finsupp.eq_zero_of_sum_eq_zero_of_nonneg {ι M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {f : ι →₀ M} (hf : 0 ≤ f)
    (h : f.sum (fun _ r => r) = 0) : f = 0 := by
  have h_of_mem_support : ∀ i ∈ f.support, f i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hf j).1 h
  have h_of_notMem_support (i : ι) (hi : i ∉ f.support) : f i = 0 := by
    simpa using hi
  show f = 0
  ext i
  by_cases hi : i ∈ f.support
  · exact h_of_mem_support i hi
  · exact h_of_notMem_support i hi

end Paclib
