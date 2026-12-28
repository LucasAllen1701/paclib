/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.Order.BigOperators.Group.Multiset`.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 24 times in Anthropic ETH) -/
theorem Multiset.sum_sub_add {M : Type*} [AddCommMonoid M] [DecidableEq M] {s t : Multiset M} (h : s ≤ t) :
    (t - s + s).sum = t.sum :=
  congrArg Multiset.sum (tsub_add_cancel_of_le h)

/-- (A5: found 3 times in Anthropic ETH) -/
theorem Multiset.sum_erase_le {M : Type*} [AddCommMonoid M] [PartialOrder M] [CanonicallyOrderedAdd M]
    [DecidableEq M] (s : Multiset M) (a : M) : (s.erase a).sum ≤ s.sum := by
  have h_of_mem (h : a ∈ s) : (s.erase a).sum ≤ s.sum := le_add_self.trans_eq (Multiset.sum_erase h)
  have h_of_notMem (h : a ∉ s) : (s.erase a).sum ≤ s.sum := (congrArg Multiset.sum (Multiset.erase_of_notMem h)).le
  show (s.erase a).sum ≤ s.sum
  by_cases h : a ∈ s
  · exact h_of_mem h
  · exact h_of_notMem h

open _root_.Multiset in
/-- The sum of a multiset of numbers, counted in layers.
(Tau Ceti: `Multiset.sum_eq_sum_range_countP_lt`) -/
theorem Multiset.sum_eq_sum_range_countP_lt {s : Multiset ℕ} {B : ℕ} (hs : ∀ x ∈ s, x ≤ B) :
    s.sum = ∑ k ∈ Finset.range B, s.countP (k < ·) := by
  have h_sum_zero : (0 : Multiset ℕ).sum = ∑ k ∈ Finset.range B, (0 : Multiset ℕ).countP (k < ·) := by
    simp
  have ha (a : ℕ) (s : Multiset ℕ) (hs : ∀ x ∈ a ::ₘ s, x ≤ B) : a ≤ B := hs a (mem_cons_self a s)
  have h_filter_lt_range (a : ℕ) (ha : a ≤ B) : (Finset.range B).filter (· < a) = Finset.range a := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have h_sum_cons (a : ℕ) (s : Multiset ℕ) (ih : (∀ x ∈ s, x ≤ B) → s.sum = ∑ k ∈ Finset.range B, s.countP (k < ·))
      (hs : ∀ x ∈ a ::ₘ s, x ≤ B) (ha : a ≤ B) : (a ::ₘ s).sum = ∑ k ∈ Finset.range B, (a ::ₘ s).countP (k < ·) := by
    rw [sum_cons, ih fun x hx => hs x (mem_cons_of_mem hx)]
    simp only [countP_cons, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    rw [h_filter_lt_range a ha, Finset.card_range, add_comm]
  have h_sum_cons_of_le (a : ℕ) (s : Multiset ℕ) (ih : (∀ x ∈ s, x ≤ B) → s.sum = ∑ k ∈ Finset.range B, s.countP (k < ·))
      (hs : ∀ x ∈ a ::ₘ s, x ≤ B) : (a ::ₘ s).sum = ∑ k ∈ Finset.range B, (a ::ₘ s).countP (k < ·) :=
    h_sum_cons a s ih hs (ha a s hs)
  show s.sum = ∑ k ∈ Finset.range B, s.countP (k < ·)
  induction s using Multiset.induction_on with
  | empty => exact h_sum_zero
  | cons a s ih => exact h_sum_cons_of_le a s ih hs

end Paclib
