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
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simp
  rcases hb.eq_or_lt with rfl | hb
  · obtain rfl : a = 1 := by linarith
    simp
  have := inner_le_Lp_mul_Lq_of_nonneg s (HolderConjugate.inv_inv ha hb hab) (fun i hi => rpow_nonneg (hf i hi) a)
    fun i hi => rpow_nonneg (hg i hi) b
  simp only [one_div, inv_inv] at this
  refine this.trans_eq ?_
  congr 2 <;> refine Finset.sum_congr rfl fun i hi => ?_
  · exact rpow_rpow_inv (hf i hi) ha.ne'
  · exact rpow_rpow_inv (hg i hi) hb.ne'

end Paclib
