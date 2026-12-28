/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2026 Chi-Yun Hsu.
-/
import Mathlib.Computability.RegularExpressions
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Computability.RegularExpressions`

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (CSLib: `mem_sum_matches'`) -/
theorem RegularExpression.mem_matches'_sum_iff {α : Type*} (rs : List (RegularExpression α)) (x : List α) :
    x ∈ rs.sum.matches' ↔ ∃ r ∈ rs, x ∈ r.matches' := by
  have h_mem_matches'_sum_nil_iff : x ∈ ([] : List (RegularExpression α)).sum.matches' ↔
      ∃ r ∈ ([] : List (RegularExpression α)), x ∈ r.matches' := by
    simp
  have h_mem_matches'_sum_cons_iff (s : RegularExpression α) (rs : List (RegularExpression α))
      (ih : x ∈ rs.sum.matches' ↔ ∃ r ∈ rs, x ∈ r.matches') : x ∈ (s :: rs).sum.matches' ↔ ∃ r ∈ s :: rs, x ∈ r.matches' := by
    simp [Language.mem_add, ih]
  show x ∈ rs.sum.matches' ↔ ∃ r ∈ rs, x ∈ r.matches'
  induction rs with
  | nil => exact h_mem_matches'_sum_nil_iff
  | cons s rs ih => exact h_mem_matches'_sum_cons_iff s rs ih

/-- A finite union of languages of regular expressions is the language of one. (CSLib: `iSup_matches'`) -/
theorem RegularExpression.exists_iSup_iSup_const_eq_matches' {α ι : Type*} {s : Set ι} (hs : s.Finite) {l : ι → Language α}
    (h : ∀ i ∈ s, ∃ r : RegularExpression α, l i = r.matches') : ∃ r : RegularExpression α, ⨆ i ∈ s, l i = r.matches' := by
  have h_insert (i : ι) (t : Set ι) (h₁ : ∃ r : RegularExpression α, l i = r.matches')
      (h₂ : ∃ r : RegularExpression α, ⨆ i ∈ t, l i = r.matches') : ∃ r : RegularExpression α, ⨆ j ∈ insert i t, l j = r.matches' := by
    obtain ⟨r, hr⟩ := h₁
    obtain ⟨r', hr'⟩ := h₂
    exact ⟨r + r', (iSup_insert (f := l)).trans (congrArg₂ (· ⊔ ·) hr hr')⟩
  have h_exists_empty : ∃ r : RegularExpression α, ⨆ i ∈ (∅ : Set ι), l i = r.matches' :=
    ⟨0, by simp only [Set.mem_empty_iff_false, iSup_false, iSup_bot]; rfl⟩
  have h_exists_insert {i : ι} {t : Set ι}
      (ih : (∀ j ∈ t, ∃ r : RegularExpression α, l j = r.matches') → ∃ r : RegularExpression α, ⨆ j ∈ t, l j = r.matches')
      (h : ∀ j ∈ insert i t, ∃ r : RegularExpression α, l j = r.matches') :
      ∃ r : RegularExpression α, ⨆ j ∈ insert i t, l j = r.matches' :=
    h_insert _ _ (h _ (Set.mem_insert _ _)) (ih fun i hi => h i (Set.mem_insert_of_mem _ hi))
  show ∃ r : RegularExpression α, ⨆ i ∈ s, l i = r.matches'
  induction s, hs using Set.Finite.induction_on with
  | empty => exact h_exists_empty
  | insert _ _ ih => exact h_exists_insert ih h

end Paclib
