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
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [forall_mem_cons] at h0 h1
    rw [sum_cons, prod_cons]
    linarith [mul_le_mul_of_nonneg_left (ih h0.2 h1.2) (sub_nonneg.2 h1.1), mul_nonneg h0.1 (sum_nonneg h0.2)]

end Paclib
