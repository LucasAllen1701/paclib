/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.SuccPred
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.SuccPred`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- The discrete intermediate value theorem: a sequence whose steps up are at most one step of the order takes every value in between.
(Tau Ceti: `Nat.exists_mem_Icc_eq_of_le_succ`) -/
theorem Nat.exists_mem_Icc_eq {α : Type*} [LinearOrder α] [SuccOrder α]
    {f : ℕ → α} {a b : ℕ} {y : α} (hab : a ≤ b)
    (hstep : ∀ i, a ≤ i → i < b → f (i + 1) ≤ Order.succ (f i))
    (ha : f a ≤ y) (hb : y ≤ f b) : ∃ i ∈ Set.Icc a b, f i = y := by
  have h_of_mem_Icc (b : ℕ) (h : ∃ i ∈ Set.Icc a b, f i = y) : ∃ i ∈ Set.Icc a (b + 1), f i = y := by
    obtain ⟨i, hi, hfi⟩ := h
    exact ⟨i, ⟨hi.1, hi.2.trans b.le_succ⟩, hfi⟩
  have h_of_not_le (b : ℕ) (hab : a ≤ b) (hstep : f (b + 1) ≤ Order.succ (f b)) (hy : ¬y ≤ f b) (hb : y ≤ f (b + 1)) :
      ∃ i ∈ Set.Icc a (b + 1), f i = y :=
    ⟨b + 1, ⟨hab.trans b.le_succ, le_rfl⟩, le_antisymm (hstep.trans (Order.succ_le_of_lt (lt_of_not_ge hy))) hb⟩
  have h_succ_of_le (b : ℕ) (ih : (∀ (i : ℕ), a ≤ i → i < b → f (i + 1) ≤ Order.succ (f i)) → y ≤ f b → ∃ i ∈ Set.Icc a b, f i = y)
      (hstep : ∀ (i : ℕ), a ≤ i → i < b + 1 → f (i + 1) ≤ Order.succ (f i)) (hy : y ≤ f b) : ∃ i ∈ Set.Icc a (b + 1), f i = y :=
    h_of_mem_Icc b (ih (fun i hai hib => hstep i hai (hib.trans b.lt_succ_self)) hy)
  have h_succ_of_not_le (b : ℕ) (hab : a ≤ b) (hstep : ∀ (i : ℕ), a ≤ i → i < b + 1 → f (i + 1) ≤ Order.succ (f i)) (hb : y ≤ f (b + 1))
      (hy : ¬y ≤ f b) : ∃ i ∈ Set.Icc a (b + 1), f i = y :=
    h_of_not_le b hab (hstep b hab b.lt_succ_self) hy hb
  have h_succ (b : ℕ) (hab : a ≤ b)
      (ih : (∀ i, a ≤ i → i < b → f (i + 1) ≤ Order.succ (f i)) → y ≤ f b → ∃ i ∈ Set.Icc a b, f i = y)
      (hstep : ∀ i, a ≤ i → i < b + 1 → f (i + 1) ≤ Order.succ (f i)) (hb : y ≤ f (b + 1)) :
      ∃ i ∈ Set.Icc a (b + 1), f i = y := by
    by_cases hy : y ≤ f b
    · exact h_succ_of_le b ih hstep hy
    · exact h_succ_of_not_le b hab hstep hb hy
  have h_exists_of_le (hb : y ≤ f a) : ∃ i ∈ Set.Icc a a, f i = y := ⟨a, ⟨le_rfl, le_rfl⟩, le_antisymm ha hb⟩
  show ∃ i ∈ Set.Icc a b, f i = y
  induction b, hab using Nat.le_induction with
  | base => exact h_exists_of_le hb
  | succ b hab ih => exact h_succ b hab ih hstep hb

end Paclib
