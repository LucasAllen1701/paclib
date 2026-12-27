/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Analysis.MeanInequalities

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Analysis.MeanInequalities`.
-/

namespace Paclib

open _root_.Real Filter

/-- Hölder's inequality in the form used for interpolation. (crypto-notes: `Real.sum_rpow_mul_rpow_le`) -/
theorem Real.sum_rpow_mul_rpow_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, f i ^ a * g i ^ b ≤ (∑ i ∈ s, f i) ^ a * (∑ i ∈ s, g i) ^ b := by
  have h_sum_rpow_rpow_inv {h : ι → ℝ} {c : ℝ} (hh : ∀ i ∈ s, 0 ≤ h i) (hc : 0 < c) : ∑ i ∈ s, (h i ^ c) ^ c⁻¹ = ∑ i ∈ s, h i :=
    Finset.sum_congr rfl fun i hi => rpow_rpow_inv (hh i hi) hc.ne'
  have h_sum_rpow_zero_mul_rpow_le (hab : 0 + b = 1) :
      ∑ i ∈ s, f i ^ (0 : ℝ) * g i ^ b ≤ (∑ i ∈ s, f i) ^ (0 : ℝ) * (∑ i ∈ s, g i) ^ b := by
    simp [show b = 1 by linarith]
  have h_sum_rpow_mul_rpow_zero_le (hab : a + 0 = 1) :
      ∑ i ∈ s, f i ^ a * g i ^ (0 : ℝ) ≤ (∑ i ∈ s, f i) ^ a * (∑ i ∈ s, g i) ^ (0 : ℝ) := by
    simp [show a = 1 by linarith]
  show ∑ i ∈ s, f i ^ a * g i ^ b ≤ (∑ i ∈ s, f i) ^ a * (∑ i ∈ s, g i) ^ b
  obtain rfl | ha' := ha.eq_or_lt
  · exact h_sum_rpow_zero_mul_rpow_le hab
  obtain rfl | hb' := hb.eq_or_lt
  · exact h_sum_rpow_mul_rpow_zero_le hab
  simpa only [one_div, inv_inv, h_sum_rpow_rpow_inv hf ha', h_sum_rpow_rpow_inv hg hb'] using inner_le_Lp_mul_Lq_of_nonneg s
    (HolderConjugate.inv_inv ha' hb' hab) (fun i hi => rpow_nonneg (hf i hi) a) fun i hi => rpow_nonneg (hg i hi) b

end Paclib
