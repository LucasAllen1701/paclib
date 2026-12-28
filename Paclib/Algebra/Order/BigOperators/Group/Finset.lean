/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Algebra.Order.BigOperators.Group.Finset`.

## From the VP ≠ VNP and ETH projects

The lemmas marked "A5" generalize statements that repeat in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0. `docs/A5-library.md` says how they were chosen.

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

open Finset

/-- Weierstrass's product inequality. (crypto-notes: `Real.one_sub_sum_le_prod_one_sub`) -/
theorem one_sub_sum_le_prod_one_sub {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {f : ι → R} (s : Finset ι)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  have cons_le (a : ι) (s : Finset ι) (ha : a ∉ s) (ih : 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i)) (h0 : 0 ≤ f a) (h1 : f a ≤ 1)
      (hs : 0 ≤ ∑ i ∈ s, f i) : 1 - ∑ i ∈ cons a s ha, f i ≤ ∏ i ∈ cons a s ha, (1 - f i) := by
    rw [sum_cons, prod_cons]
    linarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.2 h1), mul_nonneg h0 hs]
  have h_one_sub_sum_empty_le : 1 - ∑ i ∈ (∅ : Finset ι), f i ≤ ∏ i ∈ (∅ : Finset ι), (1 - f i) := by
    simp
  have h_cons (a : ι) (s : Finset ι) (ha : a ∉ s)
      (ih : (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ 1) → 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i)) (h0 : ∀ i ∈ cons a s ha, 0 ≤ f i)
      (h1 : ∀ i ∈ cons a s ha, f i ≤ 1) : 1 - ∑ i ∈ cons a s ha, f i ≤ ∏ i ∈ cons a s ha, (1 - f i) :=
    cons_le a s ha (ih (fun i hi => h0 i (mem_cons_of_mem hi)) fun i hi => h1 i (mem_cons_of_mem hi))
      (h0 a (mem_cons_self a s)) (h1 a (mem_cons_self a s)) (sum_nonneg fun i hi => h0 i (mem_cons_of_mem hi))
  show 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i)
  induction s using Finset.cons_induction with
  | empty => exact h_one_sub_sum_empty_le
  | cons a s ha ih => exact h_cons a s ha ih h0 h1

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem Finset.sum_div_const_le_sum_div {ι : Type*} (s : Finset ι) (f : ι → ℕ) (d : ℕ) : ∑ i ∈ s, f i / d ≤ (∑ i ∈ s, f i) / d := by
  classical
  have h1 : ∀ i t, i ∉ t → ∑ j ∈ t, f j / d ≤ (∑ j ∈ t, f j) / d → ∑ j ∈ insert i t, f j / d ≤ (∑ j ∈ insert i t,
      f j) / d := fun i t hi h => by
    rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (Nat.add_le_add_left h _).trans Nat.div_add_div_le_add_div
  show ∑ i ∈ s, f i / d ≤ (∑ i ∈ s, f i) / d
  exact Finset.induction_on s (by simp) h1

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Finset.sum_mul_le_sum_mul_mul {ι : Type*} {s : Finset ι} {a b c : ι → ℕ} {n : ℕ} (h : ∀ i ∈ s, a i ≤ b i * n) :
    ∑ i ∈ s, c i * a i ≤ (∑ i ∈ s, c i * b i) * n := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => (Nat.mul_le_mul_left _ (h i hi)).trans_eq (mul_assoc _ _ _).symm

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Fintype.sum_univ_le_card_mul {ι : Type*} [Fintype ι] {f : ι → ℕ} {c : ℕ} (h : ∀ i, f i ≤ c) :
    ∑ i, f i ≤ Fintype.card ι * c :=
  Finset.sum_le_card_nsmul _ _ _ fun i _ => h i

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem Finset.sum_sq_nonneg {ι R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] (s : Finset ι) (f : ι → R) :
    0 ≤ ∑ i ∈ s, f i ^ 2 :=
  Finset.sum_nonneg fun i _ => sq_nonneg (f i)

open _root_.Finset in
/-- (formal-conjectures: `Finset.exists_eq_zero_of_sum_lt_card`) -/
theorem Finset.exists_eq_zero_of_sum_lt_card {α : Type*} {s : Finset α} {f : α → ℕ} (h : ∑ a ∈ s, f a < #s) :
    ∃ a ∈ s, f a = 0 :=
  (exists_lt_of_sum_lt (h.trans_eq (card_eq_sum_ones s))).imp fun _ ha => ⟨ha.1, Nat.lt_one_iff.1 ha.2⟩

end Paclib
