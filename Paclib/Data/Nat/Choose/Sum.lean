/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Choose.Sum`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Nat _root_.Finset in
/-- The sum of the inner binomial coefficients of a row.
(Tau Ceti: `Nat.sum_Icc_choose_eq_two_pow_sub_two`) -/
theorem Nat.sum_Icc_choose_eq_two_pow_sub_two (n : ℕ) :
    ∑ i ∈ Icc 1 (n - 1), n.choose i = 2 ^ n - 2 := by
  have h_zero : ∑ i ∈ Icc 1 (0 - 1), (0 : ℕ).choose i = 2 ^ 0 - 2 := by
    simp
  have h_sum_range (n : ℕ) : ∑ k ∈ range n, (n + 1).choose (k + 1) + 2 = 2 ^ (n + 1) := by
    rw [← sum_range_choose (n + 1), sum_range_succ, sum_range_succ']
    simp
  have h_sum_Icc (n : ℕ) : ∑ i ∈ Icc 1 n, (n + 1).choose i = ∑ k ∈ range n, (n + 1).choose (k + 1) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp [add_comm 1]
  have h_succ (n : ℕ) : ∑ i ∈ Icc 1 (n + 1 - 1), (n + 1).choose i = 2 ^ (n + 1) - 2 := by
    rw [Nat.add_sub_cancel, h_sum_Icc]
    exact Nat.eq_sub_of_add_eq (h_sum_range n)
  show ∑ i ∈ Icc 1 (n - 1), n.choose i = 2 ^ n - 2
  rcases n with _ | n
  · exact h_zero
  · exact h_succ n

open _root_.Finset in
/-- The sum of a row of binomial coefficients weighted by the index, from the row above.
(Tau Ceti: `Finset.sum_antidiagonal_choose_succ_nsmul_nsmul`) -/
theorem Finset.sum_antidiagonal_choose_succ_nsmul_nsmul {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) (N : ℕ) :
    ∑ ij ∈ antidiagonal (N + 1), (N + 1).choose ij.1 • ij.1 • f ij.1 ij.2 =
      (N + 1) • ∑ ij ∈ antidiagonal N, N.choose ij.1 • f (ij.1 + 1) ij.2 := by
  rw [Nat.sum_antidiagonal_succ]
  simp only [zero_smul, smul_zero, zero_add]
  simp_rw [← mul_smul, ← Nat.add_one_mul_choose_eq, mul_smul]
  rw [smul_sum]

open _root_.Finset in
/-- Vandermonde's convolution in the upper indices.
(Tau Ceti: `Nat.sum_antidiagonal_choose_add_mul_choose_add`) -/
theorem Nat.sum_antidiagonal_choose_add_mul_choose_add (a b n : ℕ) :
    ∑ ij ∈ antidiagonal n, (a + ij.1).choose a * (b + ij.2).choose b =
      (a + b + 1 + n).choose (a + b + 1) := by
  have h_coeff (a n : ℕ) : PowerSeries.coeff n ((PowerSeries.mk 1 : PowerSeries ℤ) ^ (a + 1)) = (a + n).choose a := by
    rw [PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk]
  have h_pow : (PowerSeries.mk 1 : PowerSeries ℤ) ^ (a + b + 1 + 1) = PowerSeries.mk 1 ^ (a + 1) * PowerSeries.mk 1 ^ (b + 1) := by
    ring
  have h_cast : ((a + b + 1 + n).choose (a + b + 1) : ℤ) = ∑ ij ∈ antidiagonal n, ((a + ij.1).choose a * (b + ij.2).choose b : ℤ) := by
    rw [← h_coeff, h_pow, PowerSeries.coeff_mul]
    simp only [h_coeff]
  show ∑ ij ∈ antidiagonal n, (a + ij.1).choose a * (b + ij.2).choose b = (a + b + 1 + n).choose (a + b + 1)
  exact_mod_cast h_cast.symm

open _root_.Nat _root_.Finset in
/-- The hockey stick identity over an antidiagonal.
(Tau Ceti: `Nat.sum_antidiagonal_snd_add_choose`) -/
theorem Nat.sum_antidiagonal_choose_snd_add_add (N k m : ℕ) :
    ∑ r ∈ antidiagonal N, (r.2 + m).choose (k + m) = (N + (m + 1)).choose (k + (m + 1)) := by
  have h_sum_range : ∑ r ∈ range (N + 1), (r + m).choose (k + m) = ∑ r ∈ Icc m (N + m), r.choose (k + m) := by
    rw [range_eq_Ico, sum_Ico_add' (fun r => r.choose (k + m)) 0 (N + 1) m, zero_add, add_right_comm, Ico_add_one_right_eq_Icc]
  have h_lt (r : ℕ) (hr : r ∈ Icc m (N + m)) (hr' : r ∉ Icc (k + m) (N + m)) : r < k + m :=
    lt_of_not_ge fun h => hr' (mem_Icc.2 ⟨h, (mem_Icc.1 hr).2⟩)
  have h_sum_Icc : ∑ r ∈ Icc m (N + m), r.choose (k + m) = ∑ r ∈ Icc (k + m) (N + m), r.choose (k + m) :=
    (sum_subset (Icc_subset_Icc_left (Nat.le_add_left m k)) fun r hr hr' => choose_eq_zero_of_lt (h_lt r hr hr')).symm
  show ∑ r ∈ antidiagonal N, (r.2 + m).choose (k + m) = (N + (m + 1)).choose (k + (m + 1))
  rw [← Nat.sum_antidiagonal_swap]
  simp only [Prod.snd_swap]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, h_sum_range, h_sum_Icc]
  simpa only [add_assoc] using sum_Icc_choose (N + m) (k + m)

end Paclib
