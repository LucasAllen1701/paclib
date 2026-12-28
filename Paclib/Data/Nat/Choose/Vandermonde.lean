/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Choose.Vandermonde
import Paclib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Choose.Vandermonde`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Nat _root_.Finset in
/-- Vandermonde's convolution, weighted by a falling factorial of the index.
(Tau Ceti: `Nat.sum_range_descFactorial_mul_choose_mul_choose`) -/
theorem Nat.sum_range_descFactorial_mul_choose_mul_choose {m r : ℕ} (hmr : m ≤ r) (A B : ℕ) :
    ∑ i ∈ range (r + 1), i.descFactorial m * (A.choose i * B.choose (r - i)) =
      A.descFactorial m * (A + B - m).choose (r - m) := by
  have h_subset : Ico m (r + 1) ⊆ range (r + 1) := fun i hi => mem_range.2 (mem_Ico.1 hi).2
  have h_lt (i : ℕ) (hi : i ∈ range (r + 1)) (hi' : i ∉ Ico m (r + 1)) : i < m :=
    lt_of_not_ge fun h => hi' (mem_Ico.2 ⟨h, mem_range.1 hi⟩)
  have h_eq_zero (i : ℕ) (hi : i ∈ range (r + 1)) (hi' : i ∉ Ico m (r + 1)) : i.descFactorial m * (A.choose i * B.choose (r - i)) = 0 := by
    rw [descFactorial_eq_zero_iff_lt.2 (h_lt i hi hi'), zero_mul]
  have h_term (i : ℕ) : (m + i).descFactorial m * (A.choose (m + i) * B.choose (r - (m + i))) =
      A.descFactorial m * ((A - m).choose i * B.choose (r - m - i)) := by
    rw [← Nat.sub_sub, ← mul_assoc, descFactorial_mul_choose (le_add_right m i) A, Nat.add_sub_cancel_left, mul_assoc]
  have h_sum : ∑ i ∈ range (r + 1), i.descFactorial m * (A.choose i * B.choose (r - i)) = A.descFactorial m * (A - m + B).choose (r - m) := by
    rw [← sum_subset h_subset h_eq_zero, sum_Ico_eq_sum_range, Nat.sub_add_comm hmr, add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (A - m).choose i * B.choose j) (r - m), mul_sum]
    exact sum_congr rfl fun i _ => h_term i
  have h_of_le (hmA : m ≤ A) :
      ∑ i ∈ range (r + 1), i.descFactorial m * (A.choose i * B.choose (r - i)) = A.descFactorial m * (A + B - m).choose (r - m) := by
    rw [h_sum, Nat.sub_add_comm hmA]
  have h_of_lt (hmA : A < m) :
      ∑ i ∈ range (r + 1), i.descFactorial m * (A.choose i * B.choose (r - i)) = A.descFactorial m * (A + B - m).choose (r - m) := by
    rw [h_sum, descFactorial_eq_zero_iff_lt.2 hmA, zero_mul, zero_mul]
  show ∑ i ∈ range (r + 1), i.descFactorial m * (A.choose i * B.choose (r - i)) = A.descFactorial m * (A + B - m).choose (r - m)
  rcases le_or_gt m A with hmA | hmA
  · exact h_of_le hmA
  · exact h_of_lt hmA

open _root_.Nat in
/-- The middle binomial coefficients are supermultiplicative.
(Tau Ceti: `Nat.choose_middle_mul_choose_middle_le`) -/
theorem Nat.choose_middle_mul_choose_middle_le (a b : ℕ) :
    a.choose (a / 2) * b.choose (b / 2) ≤ (a + b).choose ((a + b) / 2) :=
  calc a.choose (a / 2) * b.choose (b / 2)
    _ ≤ (a + b).choose (a / 2 + b / 2) := by
      rw [add_choose_eq]
      exact Finset.single_le_sum_of_canonicallyOrdered
        (f := fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2) (i := (a / 2, b / 2)) (by simp)
    _ ≤ (a + b).choose ((a + b) / 2) := choose_le_middle _ _

open _root_.Nat in
/-- The product of middle binomial coefficients is at most the middle binomial coefficient of the sum.
(Tau Ceti: `Nat.prod_choose_middle_le_choose_sum_middle`) -/
theorem Nat.prod_choose_middle_le_choose_sum_middle {ι : Type*} (s : Finset ι) (d : ι → ℕ) :
    ∏ i ∈ s, (d i).choose (d i / 2) ≤ (∑ i ∈ s, d i).choose ((∑ i ∈ s, d i) / 2) := by
  classical
  have h_empty : ∏ i ∈ (∅ : Finset ι), (d i).choose (d i / 2) ≤ (∑ i ∈ ∅, d i).choose ((∑ i ∈ ∅, d i) / 2) := by
    simp
  have h_insert (i : ι) (s : Finset ι) (hi : i ∉ s)
      (ih : ∏ i ∈ s, (d i).choose (d i / 2) ≤ (∑ i ∈ s, d i).choose ((∑ i ∈ s, d i) / 2)) :
      ∏ i ∈ insert i s, (d i).choose (d i / 2) ≤ (∑ i ∈ insert i s, d i).choose ((∑ i ∈ insert i s, d i) / 2) := by
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (mul_le_mul_left _ ih).trans (choose_middle_mul_choose_middle_le _ _)
  show ∏ i ∈ s, (d i).choose (d i / 2) ≤ (∑ i ∈ s, d i).choose ((∑ i ∈ s, d i) / 2)
  induction s using Finset.induction_on with
  | empty => exact h_empty
  | @insert i s hi ih => exact h_insert i s hi ih

end Paclib
