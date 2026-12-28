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
  have h_val_succAbove : ∀ {n : ℕ} (p : Fin (n + 1)) (i : Fin n),
      (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else (i : ℕ) + 1 :=
    fun p i => apply_ite Fin.val _ _ _
  have h_val_lt : ↑k < n := k.isLt
  show (natAdd n j).succAbove (castAdd m k) = castAdd (m + 1) k
  ext
  simp only [h_val_succAbove, val_castAdd, val_natAdd]
  split_ifs <;> omega

open _root_.Fin in
/-- Skipping a value of the second block, on the second block.
(Tau Ceti: `Fin.natAdd_succAbove_natAdd`) -/
theorem Fin.succAbove_natAdd_natAdd {n m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    (natAdd n j).succAbove (natAdd n i) = natAdd n (j.succAbove i) := by
  have h_val_succAbove : ∀ {n : ℕ} (p : Fin (n + 1)) (i : Fin n),
      (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else (i : ℕ) + 1 :=
    fun p i => apply_ite Fin.val _ _ _
  show (natAdd n j).succAbove (natAdd n i) = natAdd n (j.succAbove i)
  ext
  simp only [h_val_succAbove, val_natAdd]
  split_ifs <;> omega

open _root_.Fin in
/-- An index is `i.succ`, `i.castSucc`, or one that skips `i.succ` and does not come from `i`.
(Tau Ceti: `Fin.eq_succ_or_eq_castSucc_or_eq_succAbove`) -/
theorem Fin.eq_succ_or_eq_castSucc_or_eq_succAbove {n : ℕ} (i : Fin n) (j : Fin (n + 1)) :
    j = i.succ ∨ j = i.castSucc ∨ ∃ k, k ≠ i ∧ j = i.succ.succAbove k := by
  have h_of_eq (k : Fin n) (hk : k = i) :
      i.succ.succAbove k = i.succ ∨ i.succ.succAbove k = i.castSucc ∨ ∃ l, l ≠ i ∧ i.succ.succAbove k = i.succ.succAbove l :=
    .inr (.inl (hk ▸ succAbove_succ_self k))
  have h_of_ne (k : Fin n) (hk : k ≠ i) :
      i.succ.succAbove k = i.succ ∨ i.succ.succAbove k = i.castSucc ∨ ∃ l, l ≠ i ∧ i.succ.succAbove k = i.succ.succAbove l :=
    .inr (.inr ⟨k, hk, rfl⟩)
  show j = i.succ ∨ j = i.castSucc ∨ ∃ k, k ≠ i ∧ j = i.succ.succAbove k
  obtain rfl | ⟨k, rfl⟩ := eq_self_or_eq_succAbove i.succ j
  · exact .inl rfl
  by_cases hk : k = i
  · exact h_of_eq k hk
  · exact h_of_ne k hk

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
  have h_ite_of_eq (hpq : p ≠ q) (z : Fin (n + 1)) (hz : z = p) : q ≠ p ∧ b q = b z :=
    ⟨hpq.symm, hz ▸ h.symm⟩
  have h_ite (hpq : p ≠ q) (z : Fin (n + 1)) : (if z = p then q else z) ≠ p ∧ b (if z = p then q else z) = b z := by
    split_ifs with hz
    · exact h_ite_of_eq hpq z hz
    · exact ⟨hz, rfl⟩
  have h_eq_of_ite_eq (z w : Fin (n + 1)) (hz : z ≠ q) (hw : w ≠ q) (hzw : (if z = p then q else z) = if w = p then q else w) : z = w := by
    grind
  have h_of_ne (hpq : p ≠ q) : Function.Injective (b ∘ q.succAbove) := fun x y hxy =>
    succAbove_right_injective (h_eq_of_ite_eq _ _ (succAbove_ne q x) (succAbove_ne q y)
      (eq_of_injective_comp_succAbove hp (h_ite hpq _).1 (h_ite hpq _).1 ((h_ite hpq _).2.trans (hxy.trans (h_ite hpq _).2.symm))))
  show Function.Injective (b ∘ q.succAbove)
  rcases eq_or_ne p q with rfl | hpq
  · exact hp
  · exact h_of_ne hpq

open _root_.Fin in
/-- Leaving out an index whose value occurs again does not change the range.
(Tau Ceti: `Fin.range_comp_succAbove_of_eq`) -/
theorem Fin.range_comp_succAbove_of_eq {α : Type*} {n : ℕ} {b : Fin (n + 1) → α}
    {p q : Fin (n + 1)} (hpq : p ≠ q) (h : b p = b q) :
    Set.range (b ∘ p.succAbove) = Set.range b := by
  have h_mem_of_ne (i : Fin (n + 1)) (hi : i ≠ p) : b i ∈ Set.range (b ∘ p.succAbove) := by
    obtain ⟨z, rfl⟩ := exists_succAbove_eq hi
    exact ⟨z, rfl⟩
  have h_mem_of_eq (i : Fin (n + 1)) (hi : i = p) : b i ∈ Set.range (b ∘ p.succAbove) := by
    rw [hi, h]
    exact h_mem_of_ne q hpq.symm
  have h_mem (i : Fin (n + 1)) : b i ∈ Set.range (b ∘ p.succAbove) := by
    by_cases hi : i = p
    · exact h_mem_of_eq i hi
    · exact h_mem_of_ne i hi
  show Set.range (b ∘ p.succAbove) = Set.range b
  exact (Set.range_comp_subset_range _ _).antisymm (Set.range_subset_iff.2 h_mem)

end Paclib
