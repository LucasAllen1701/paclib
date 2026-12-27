/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Algebra.Order.BigOperators.Group.Finset`.
-/

namespace Paclib

open Finset

/-- Weierstrass's product inequality. (crypto-notes: `Real.one_sub_sum_le_prod_one_sub`) -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} {f : ι → ℝ} (s : Finset ι) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  have cons_le (a : ι) (s : Finset ι) (ha : a ∉ s) (ih : 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i)) (h0 : 0 ≤ f a) (h1 : f a ≤ 1)
      (hs : 0 ≤ ∑ i ∈ s, f i) : 1 - ∑ i ∈ cons a s ha, f i ≤ ∏ i ∈ cons a s ha, (1 - f i) := by
    rw [sum_cons, prod_cons]
    linarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.2 h1), mul_nonneg h0 hs]
  show 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i)
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    exact cons_le a s ha (ih (fun i hi => h0 i (mem_cons_of_mem hi)) fun i hi => h1 i (mem_cons_of_mem hi))
      (h0 a (mem_cons_self a s)) (h1 a (mem_cons_self a s)) (sum_nonneg fun i hi => h0 i (mem_cons_of_mem hi))

end Paclib
