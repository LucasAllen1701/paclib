/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Fin.SuccPred`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Fin in
/-- Skipping a value of the second block leaves the first block alone.
(Tau Ceti: `Fin.natAdd_succAbove_castAdd`) -/
theorem Fin.succAbove_natAdd_castAdd {n m : ℕ} (j : Fin (m + 1)) (k : Fin n) :
    (natAdd n j).succAbove (castAdd m k) = castAdd (m + 1) k := by
  have val_succAbove : ∀ {n : ℕ} (p : Fin (n + 1)) (i : Fin n),
      (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else (i : ℕ) + 1 :=
    fun p i => apply_ite Fin.val _ _ _
  ext
  simp only [val_succAbove, val_castAdd, val_natAdd]
  have := k.isLt
  split_ifs <;> omega

open _root_.Fin in
/-- Skipping a value of the second block, on the second block.
(Tau Ceti: `Fin.natAdd_succAbove_natAdd`) -/
theorem Fin.succAbove_natAdd_natAdd {n m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    (natAdd n j).succAbove (natAdd n i) = natAdd n (j.succAbove i) := by
  have val_succAbove : ∀ {n : ℕ} (p : Fin (n + 1)) (i : Fin n),
      (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else (i : ℕ) + 1 :=
    fun p i => apply_ite Fin.val _ _ _
  ext
  simp only [val_succAbove, val_natAdd]
  split_ifs <;> omega

open _root_.Fin in
/-- An index is `i.succ`, `i.castSucc`, or one that skips `i.succ` and does not come from `i`.
(Tau Ceti: `Fin.eq_succ_or_eq_castSucc_or_eq_succAbove`) -/
theorem Fin.eq_succ_or_eq_castSucc_or_eq_succAbove {n : ℕ} (i : Fin n) (j : Fin (n + 1)) :
    j = i.succ ∨ j = i.castSucc ∨ ∃ k, k ≠ i ∧ j = i.succ.succAbove k := by
  obtain rfl | ⟨k, rfl⟩ := eq_self_or_eq_succAbove i.succ j
  · exact .inl rfl
  by_cases hk : k = i
  · exact .inr (.inl (hk ▸ succAbove_succ_self k))
  · exact .inr (.inr ⟨k, hk, rfl⟩)

open _root_.Fin in
/-- If `b` is injective without the index `q`, then it separates any two indices other than `q`.
(Tau Ceti: `Fin.eq_of_injective_comp_succAbove`) -/
theorem Fin.eq_of_injective_comp_succAbove {α : Sort*} {n : ℕ} {b : Fin (n + 1) → α} {q : Fin (n + 1)}
    (hq : Function.Injective (b ∘ q.succAbove)) {i j : Fin (n + 1)} (hi : i ≠ q) (hj : j ≠ q)
    (h : b i = b j) : i = j := by
  obtain ⟨i, rfl⟩ := exists_succAbove_eq hi
  obtain ⟨j, rfl⟩ := exists_succAbove_eq hj
  exact congrArg _ (hq h)

open _root_.Fin in
/-- If `b p = b q`, leaving out `q` in place of `p` keeps `b` injective.
(Tau Ceti: `Fin.injective_comp_succAbove_of_eq`) -/
theorem Fin.injective_comp_succAbove_of_eq {α : Sort*} {n : ℕ} {b : Fin (n + 1) → α} {p q : Fin (n + 1)}
    (h : b p = b q) (hp : Function.Injective (b ∘ p.succAbove)) :
    Function.Injective (b ∘ q.succAbove) := by
  obtain rfl | hpq := eq_or_ne p q
  · exact hp
  intro x y hxy
  have key (z : Fin (n + 1)) :
      (if z = p then q else z) ≠ p ∧ b (if z = p then q else z) = b z := by
    split_ifs with hzp
    · exact ⟨hpq.symm, hzp ▸ h.symm⟩
    · exact ⟨hzp, rfl⟩
  have hx := key (q.succAbove x)
  have hy := key (q.succAbove y)
  have := eq_of_injective_comp_succAbove hp hx.1 hy.1 (hx.2.trans (hxy.trans hy.2.symm))
  refine succAbove_right_injective (p := q) ?_
  split_ifs at this with h₁ h₂ h₂
  · exact h₁.trans h₂.symm
  · exact absurd this.symm (succAbove_ne q y)
  · exact absurd this (succAbove_ne q x)
  · exact this

open _root_.Fin in
/-- Leaving out an index whose value occurs again does not change the range.
(Tau Ceti: `Fin.range_comp_succAbove_of_eq`) -/
theorem Fin.range_comp_succAbove_of_eq {α : Type*} {n : ℕ} {b : Fin (n + 1) → α}
    {p q : Fin (n + 1)} (hpq : p ≠ q) (h : b p = b q) :
    Set.range (b ∘ p.succAbove) = Set.range b := by
  refine (Set.range_comp_subset_range _ _).antisymm ?_
  rintro _ ⟨i, rfl⟩
  by_cases hi : i = p
  · obtain ⟨z, hz⟩ := exists_succAbove_eq hpq.symm
    exact ⟨z, by simp [hz, hi, h]⟩
  · obtain ⟨z, hz⟩ := exists_succAbove_eq hi
    exact ⟨z, by simp [hz]⟩

end Paclib
