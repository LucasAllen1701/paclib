/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 Lean FRO, LLC.
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finset.DenselyOrdered
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finset.Max`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset _root_.Set in
/-- (Tau Ceti: `Finset.exists_right_gap`) -/
theorem Finset.exists_right_gap {R : Type*} [LinearOrder R] [DenselyOrdered R] (S : Finset R) {r b : R} (hrb : r < b) :
    ∃ c, r < c ∧ c < b ∧ ∀ x ∈ S, r < x → c < x := by
  classical
  obtain ⟨c, hrc, hc⟩ := _root_.Finset.exists_between (s := {r}) (t := insert b (S.filter (r < ·)))
    (_root_.Finset.singleton_nonempty r) (insert_nonempty _ _) (by simp +contextual [hrb])
  exact ⟨c, hrc r (mem_singleton_self r), hc b (mem_insert_self _ _),
    fun x hx hrx => hc x (mem_insert_of_mem (mem_filter.2 ⟨hx, hrx⟩))⟩

open _root_.Finset in
/-- The last point where a function on a finite set is least.
(Tau Ceti: `Finset.exists_last_min_image`) -/
theorem Finset.exists_last_min_image {α β : Type*} [LinearOrder α] [LinearOrder β]
    (s : Finset α) (f : α → β) (hs : s.Nonempty) :
    ∃ a ∈ s, (∀ b ∈ s, f a ≤ f b) ∧ ∀ b ∈ s, a < b → f a < f b := by
  classical
  have ht (a : α) (ha : a ∈ s) : {b ∈ s | f b = f a}.Nonempty := ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have hlast (a : α) (ht : {b ∈ s | f b = f a}.Nonempty) :
      {b ∈ s | f b = f a}.max' ht ∈ s ∧ f ({b ∈ s | f b = f a}.max' ht) = f a :=
    mem_filter.mp (({b ∈ s | f b = f a}).max'_mem ht)
  have h_max'_le (a : α) (hmin : ∀ x' ∈ s, f a ≤ f x') {t : Finset α} (ht : t.Nonempty) (hlast : t.max' ht ∈ s ∧ f (t.max' ht) = f a) :
      ∀ b ∈ s, f (t.max' ht) ≤ f b := by
    intro b hb
    rw [hlast.2]
    exact hmin b hb
  have h_max'_filter_eq_lt (a : α) (hmin : ∀ x' ∈ s, f a ≤ f x') (ht : {b ∈ s | f b = f a}.Nonempty)
      (hlast : {b ∈ s | f b = f a}.max' ht ∈ s ∧ f ({b ∈ s | f b = f a}.max' ht) = f a) :
      ∀ b ∈ s, {b ∈ s | f b = f a}.max' ht < b → f ({b ∈ s | f b = f a}.max' ht) < f b := by
    intro b hb hab
    rw [hlast.2]
    refine lt_of_le_of_ne (hmin b hb) fun h => ?_
    exact hab.not_ge (({b ∈ s | f b = f a}).le_max' b (mem_filter.mpr ⟨hb, h.symm⟩))
  have h_apply_max'_le (a : α) (ha : a ∈ s) (hmin : ∀ x' ∈ s, f a ≤ f x') : ∀ b ∈ s, f ({b ∈ s | f b = f a}.max' (ht a ha)) ≤ f b :=
    h_max'_le a hmin (ht a ha) (hlast a (ht a ha))
  have h_apply_max'_lt (a : α) (ha : a ∈ s) (hmin : ∀ x' ∈ s, f a ≤ f x') :
      ∀ b ∈ s, {b ∈ s | f b = f a}.max' (ht a ha) < b → f ({b ∈ s | f b = f a}.max' (ht a ha)) < f b :=
    h_max'_filter_eq_lt a hmin (ht a ha) (hlast a (ht a ha))
  have h_of_mem_of_le (a : α) (ha : a ∈ s) (hmin : ∀ x' ∈ s, f a ≤ f x') : ∃ a ∈ s, (∀ b ∈ s, f a ≤ f b) ∧ ∀ b ∈ s, a < b → f a < f b := by
    refine ⟨(s.filter fun b => f b = f a).max' (ht a ha), (hlast a (ht a ha)).1, ?_, ?_⟩
    · exact h_apply_max'_le a ha hmin
    · exact h_apply_max'_lt a ha hmin
  show ∃ a ∈ s, (∀ b ∈ s, f a ≤ f b) ∧ ∀ b ∈ s, a < b → f a < f b
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image f hs
  exact h_of_mem_of_le a ha hmin

end Paclib
