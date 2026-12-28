/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Fin.Tuple`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- A point between the first and the last value of a sequence lies in one of its steps. The sequence need not be monotone.
(Tau Ceti: `exists_mem_Icc_castSucc_succ`) -/
theorem Fin.exists_mem_Icc_castSucc_succ {β : Type*} [LinearOrder β] {n : ℕ}
    (a : Fin (n + 1) → β) (hn : n ≠ 0)
    {x : β} (hx : x ∈ Set.Icc (a 0) (a (Fin.last n))) :
    ∃ i : Fin n, x ∈ Set.Icc (a i.castSucc) (a i.succ) := by
  have h_exists_le_succ (n : ℕ) (a : Fin (n + 1 + 1) → β) (hx : x ∈ Set.Icc (a 0) (a (Fin.last (n + 1)))) : ∃ i : Fin (n + 1), x ≤ a i.succ :=
    ⟨Fin.last n, hx.2⟩
  have h_lt_find (n : ℕ) (a : Fin (n + 1 + 1) → β) (h : ∃ i : Fin (n + 1), x ≤ a i.succ) (i : Fin n) (hi : Fin.find _ h = i.succ) :
      i.castSucc < Fin.find _ h := by
    rw [hi]
    exact i.castSucc_lt_succ
  have h_apply_le (n : ℕ) (a : Fin (n + 1 + 1) → β) (h : ∃ i : Fin (n + 1), x ≤ a i.succ) (i : Fin n) (hi : Fin.find _ h = i.succ) :
      a i.succ.castSucc ≤ x :=
    (not_le.1 (Fin.find_min h (h_lt_find n a h i hi))).le
  have h_apply_find_le (n : ℕ) (a : Fin (n + 1 + 1) → β) (hx : x ∈ Set.Icc (a 0) (a (Fin.last (n + 1)))) (h : ∃ i : Fin (n + 1), x ≤ a i.succ) :
      a (Fin.find _ h).castSucc ≤ x := by
    cases hi : Fin.find _ h using Fin.cases with
    | zero => exact hx.1
    | succ i => exact h_apply_le n a h i hi
  have h_succ (n : ℕ) (a : Fin (n + 1 + 1) → β) (hx : x ∈ Set.Icc (a 0) (a (Fin.last (n + 1)))) :
      ∃ i : Fin (n + 1), x ∈ Set.Icc (a i.castSucc) (a i.succ) :=
    ⟨_, h_apply_find_le n a hx (h_exists_le_succ n a hx), Fin.find_spec (h_exists_le_succ n a hx)⟩
  show ∃ i : Fin n, x ∈ Set.Icc (a i.castSucc) (a i.succ)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact h_succ n a hx

open _root_.Set in
/-- The steps of a finite sequence and the two rays at its ends cover a linear order.
(Tau Ceti: `univ_eq_Iic_union_Ici_union_iUnion_Icc_castSucc_succ`) -/
theorem Fin.Iic_union_Ici_union_iUnion_Icc_castSucc_succ {β : Type*} [LinearOrder β] {n : ℕ}
    (b : Fin (n + 1) → β) :
    (Set.Iic (b 0) ∪ Set.Ici (b (Fin.last n))) ∪ ⋃ j : Fin n, Set.Icc (b j.castSucc) (b j.succ) =
      Set.univ := by
  have h_ne_zero (x : β) (hl : ¬x ≤ b 0) (hr : ¬b (Fin.last n) ≤ x) : n ≠ 0 := by
    rintro rfl
    exact hr (le_of_not_ge hl)
  have h_of_le_zero (x : β) (hl : x ≤ b 0) : x ∈ (Set.Iic (b 0) ∪ Set.Ici (b (Fin.last n))) ∪ ⋃ j : Fin n, Set.Icc (b j.castSucc) (b j.succ) :=
    Or.inl (Or.inl hl)
  have h_of_last_le (x : β) (hr : b (Fin.last n) ≤ x) : x ∈ (Set.Iic (b 0) ∪ Set.Ici (b (Fin.last n))) ∪ ⋃ j : Fin n, Set.Icc (b j.castSucc) (b j.succ) :=
    Or.inl (Or.inr hr)
  have h_of_not_le (x : β) (hl : ¬x ≤ b 0) (hr : ¬b (Fin.last n) ≤ x) :
      x ∈ (Set.Iic (b 0) ∪ Set.Ici (b (Fin.last n))) ∪ ⋃ j : Fin n, Set.Icc (b j.castSucc) (b j.succ) :=
    Or.inr (Set.mem_iUnion.2 (exists_mem_Icc_castSucc_succ b (h_ne_zero x hl hr) ⟨le_of_not_ge hl, le_of_not_ge hr⟩))
  show (Set.Iic (b 0) ∪ Set.Ici (b (Fin.last n))) ∪ ⋃ j : Fin n, Set.Icc (b j.castSucc) (b j.succ) = Set.univ
  refine Set.eq_univ_of_forall fun x => ?_
  by_cases hl : x ≤ b 0
  · exact h_of_le_zero x hl
  by_cases hr : b (Fin.last n) ≤ x
  · exact h_of_last_le x hr
  · exact h_of_not_le x hl hr

open _root_.Fin in
/-- A sequence that starts above `c`, ends below `c` and never takes the value `c` crosses it in one step.
(Tau Ceti: `Fin.exists_succ_lt_lt_castSucc`) -/
theorem Fin.exists_succ_lt_and_lt_castSucc {α : Type*} [LinearOrder α] {k : ℕ} {g : Fin (k + 1) → α}
    {c : α} (hne : ∀ i, g i ≠ c)
    (h0 : c < g 0) (hl : g (last k) < c) :
    ∃ i : Fin k, g i.succ < c ∧ c < g i.castSucc := by
  have hk : k ≠ 0 := by
    rintro rfl
    exact (h0.trans' hl).false
  show ∃ (i : Fin k), g i.succ < c ∧ c < g i.castSucc
  obtain ⟨i, hi⟩ := Fin.exists_mem_Icc_castSucc_succ (β := αᵒᵈ) (fun j => OrderDual.toDual (g j)) hk (x := OrderDual.toDual c)
    ⟨h0.le, hl.le⟩
  exact ⟨i, lt_of_le_of_ne hi.2 (hne _), lt_of_le_of_ne hi.1 (hne _).symm⟩

end Paclib
