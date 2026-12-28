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
  rcases n with _ | n
  · simp
  have h := sum_range_choose (n + 1)
  rw [sum_range_succ, sum_range_succ'] at h
  rw [Nat.add_sub_cancel, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, add_comm 1]
  simp at h
  omega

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
  have h := congrArg (PowerSeries.coeff (R := ℤ) n)
    (pow_add (PowerSeries.mk 1 : PowerSeries ℤ) (a + 1) (b + 1))
  rw [show a + 1 + (b + 1) = a + b + 1 + 1 by omega, PowerSeries.mk_one_pow_eq_mk_choose_add,
    PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.mk_one_pow_eq_mk_choose_add,
    PowerSeries.coeff_mul] at h
  simp only [PowerSeries.coeff_mk] at h
  exact_mod_cast h.symm

open _root_.Nat _root_.Finset in
/-- The hockey stick identity over an antidiagonal.
(Tau Ceti: `Nat.sum_antidiagonal_snd_add_choose`) -/
theorem Nat.sum_antidiagonal_choose_snd_add_add (N k m : ℕ) :
    ∑ r ∈ antidiagonal N, (r.2 + m).choose (k + m) = (N + (m + 1)).choose (k + (m + 1)) := by
  rw [← Nat.sum_antidiagonal_swap]
  simp only [Prod.snd_swap]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    ∑ r ∈ range (N + 1), (r + m).choose (k + m) =
        ∑ r ∈ Icc m (N + m), r.choose (k + m) := by
      convert! (sum_map (range (N + 1)) (addRightEmbedding m)
        (fun r => r.choose (k + m))).symm using 2
      rw [range_eq_Ico, map_add_right_Ico, zero_add, add_right_comm,
        Ico_add_one_right_eq_Icc]
    _ = ∑ r ∈ Icc (k + m) (N + m), r.choose (k + m) := by
      symm
      apply sum_subset (by intro r hr; simp only [mem_Icc] at *; omega)
      intro r hr hnot
      apply choose_eq_zero_of_lt
      simp only [mem_Icc] at *
      omega
    _ = (N + (m + 1)).choose (k + (m + 1)) := by
      simpa only [add_assoc] using sum_Icc_choose (N + m) (k + m)

end Paclib
