/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Multiset.Sort`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Multiset in
/-- (Tau Ceti: `Multiset.sort_add`) -/
theorem Multiset.sort_add {α : Type*} (r : α → α → Prop) [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r] {s t : Multiset α} (h : ∀ a ∈ s, ∀ b ∈ t, r a b) :
    (s + t).sort r = s.sort r ++ t.sort r := by
  have h_perm_sort : ((s + t).sort r).Perm (s.sort r ++ t.sort r) := by
    rw [← coe_eq_coe, ← coe_add, sort_eq, sort_eq, sort_eq]
  have h_pairwise_sort : List.Pairwise r (s.sort r ++ t.sort r) :=
    List.pairwise_append.2 ⟨pairwise_sort _ _, pairwise_sort _ _,
      fun a ha b hb => h a ((mem_sort _).1 ha) b ((mem_sort _).1 hb)⟩
  show (s + t).sort r = s.sort r ++ t.sort r
  refine List.Perm.eq_of_pairwise' (r := r) (pairwise_sort _ _) ?_ ?_
  · exact h_pairwise_sort
  · exact h_perm_sort

open _root_.Multiset in
/-- (Tau Ceti: `Multiset.eq_sort_iff`) -/
theorem Multiset.eq_sort_iff {α : Type*} (r : α → α → Prop) [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r] {l : List α} {s : Multiset α} :
    l = s.sort r ↔ l.Pairwise r ∧ (l : Multiset α) = s := by
  have h_pairwise_and_eq : l = s.sort r → List.Pairwise r l ∧ ↑l = s := by
    rintro rfl
    exact ⟨pairwise_sort _ _, sort_eq _ _⟩
  have h_eq_sort_of_pairwise_and_eq : List.Pairwise r l ∧ ↑l = s → l = s.sort r := by
    rintro ⟨hl, rfl⟩
    exact (List.mergeSort_eq_self r hl).symm
  show l = s.sort r ↔ l.Pairwise r ∧ (l : Multiset α) = s
  constructor
  · exact h_pairwise_and_eq
  · exact h_eq_sort_of_pairwise_and_eq

end Paclib
