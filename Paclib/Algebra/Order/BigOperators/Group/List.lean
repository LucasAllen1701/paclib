/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.Order.BigOperators.Group.List`.
-/

namespace Paclib

/-- (A5: 4 statements, found 13 times in Anthropic VP ≠ VNP, OpenAI SAT, OpenAI VP ≠ VNP) -/
theorem List.sum_map_le_length_mul {ι : Type*} {l : List ι} {f : ι → ℕ} {c : ℕ} (h : ∀ i ∈ l, f i ≤ c) :
    (l.map f).sum ≤ l.length * c :=
  (List.sum_le_length_nsmul _ c (by simpa using h)).trans_eq (by simp)

/-- (A5: found 3 times in Anthropic ETH, OpenAI SAT, OpenAI VP ≠ VNP) -/
theorem List.length_flatMap_le_length_mul {α β : Type*} {l : List α} {f : α → List β} {c : ℕ} (h : ∀ a ∈ l, (f a).length ≤ c) :
    (l.flatMap f).length ≤ l.length * c :=
  List.length_flatMap.trans_le (List.sum_map_le_length_mul h)

/-- (A5: found 2 times in Anthropic ETH) -/
theorem List.sum_map_le_mul_sum_map {ι R : Type*} [NonUnitalNonAssocSemiring R] [Preorder R] [IsOrderedAddMonoid R] {f g : ι → R} {a : R}
    {l : List ι} (h : ∀ i ∈ l, f i ≤ a * g i) : (l.map f).sum ≤ a * (l.map g).sum :=
  (List.sum_le_sum h).trans_eq (List.sum_map_mul_left l g a)

/-- (A5: found 2 times in Anthropic ETH) -/
theorem List.sum_map_le_sum {α M : Type*} [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M]
    {f : α → M} {l : List α} {l' : List M}
    (h : List.Forall₂ (fun a b => f a ≤ b) l l') : (l.map f).sum ≤ l'.sum := by
  have h_sum_map_nil_le : (([] : List α).map f).sum ≤ ([] : List M).sum := by
    simp
  have h_sum_map_cons_le_sum_cons {a : α} {b : M} {l : List α} {l' : List M} (h : f a ≤ b) (ih : (l.map f).sum ≤ l'.sum) :
      ((a :: l).map f).sum ≤ (b :: l').sum := by
    simpa using add_le_add h ih
  show (l.map f).sum ≤ l'.sum
  induction h with
  | nil => exact h_sum_map_nil_le
  | cons h _ ih => exact h_sum_map_cons_le_sum_cons h ih

end Paclib
