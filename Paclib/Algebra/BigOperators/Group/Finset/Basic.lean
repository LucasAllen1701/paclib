/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.BigOperators.Group.Finset.Basic`.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 2 times in OpenAI SAT) -/
theorem List.Nodup.sum_map {α M : Type*} [Fintype α] [AddCommMonoid M] {l : List α} (h : ∀ a, a ∈ l) (hl : l.Nodup)
    (f : α → M) : (l.map f).sum = ∑ a, f a := by
  classical
  rw [← List.sum_toFinset f hl]
  congr 1
  ext; simp [h]

open _root_.Multiset in
/-- (Tau Ceti: `Multiset.sum_filter_count_eq_countP`) -/
theorem Multiset.sum_filter_toFinset_count {α : Type*} (p : α → Prop) [DecidablePred p] [DecidableEq α] (s : Multiset α) :
    ∑ x ∈ s.toFinset with p x, s.count x = s.countP p := by
  induction s using Quot.induction_on
  simpa using Finset.sum_filter_count_eq_countP p _

open _root_.Multiset in
/-- (Tau Ceti: `Multiset.filter_sum`) -/
theorem Multiset.filter_sum {α ι : Type*} (p : α → Prop) [DecidablePred p] (s : Finset ι) (f : ι → Multiset α) :
    filter p (∑ i ∈ s, f i) = ∑ i ∈ s, filter p (f i) :=
  map_sum (⟨⟨filter p, filter_zero p⟩, filter_add p⟩ : Multiset α →+ Multiset α) f s

open _root_.Multiset in
/-- (Tau Ceti: `Multiset.prod_map_filter`) -/
@[to_additive /-- (additive version) -/]
theorem Multiset.prod_map_filter {α : Type*} (p : α → Prop) [DecidablePred p] {M : Type*} [CommMonoid M] (s : Multiset α) (f : α → M) :
    ((s.filter p).map f).prod = (s.map fun x => if p x then f x else 1).prod := by
  have h_prod_map_filter_zero : (((0 : Multiset α).filter p).map f).prod = ((0 : Multiset α).map fun x => if p x then f x else 1).prod := by
    simp
  have h_prod_map_filter_cons (a : α) (s : Multiset α) (ih : ((s.filter p).map f).prod = (s.map fun x => if p x then f x else 1).prod) :
      (((a ::ₘ s).filter p).map f).prod = ((a ::ₘ s).map fun x => if p x then f x else 1).prod := by
    by_cases h : p a <;> simp [h, ih]
  show ((s.filter p).map f).prod = (s.map fun x => if p x then f x else 1).prod
  induction s using Multiset.induction_on with
  | empty => exact h_prod_map_filter_zero
  | cons a s ih => exact h_prod_map_filter_cons a s ih

end Paclib
