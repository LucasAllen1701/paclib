/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Interval.Set.Monotone`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Set in
/-- (Tau Ceti: `exists_lt_mem_Ioc_of_mem_Ioc`) -/
theorem Set.exists_lt_mem_Ioc_of_mem_Ioc {α : Type*} [LinearOrder α] {τ : ℕ → α}
    {n : ℕ} {t : α} (ht : t ∈ Ioc (τ 0) (τ n)) :
    ∃ j < n, t ∈ Ioc (τ j) (τ (j + 1)) := by
  have h_of_le (n : ℕ) (h : ∃ j < n, t ∈ Ioc (τ j) (τ (j + 1))) : ∃ j < n + 1, t ∈ Ioc (τ j) (τ (j + 1)) := by
    obtain ⟨j, hj, htj⟩ := h
    exact ⟨j, hj.trans n.lt_succ_self, htj⟩
  have h_succ_of_le (n : ℕ) (ih : t ∈ Ioc (τ 0) (τ n) → ∃ j < n, t ∈ Ioc (τ j) (τ (j + 1))) (ht : t ∈ Ioc (τ 0) (τ (n + 1)))
      (htn : t ≤ τ n) : ∃ j < n + 1, t ∈ Ioc (τ j) (τ (j + 1)) :=
    h_of_le n (ih ⟨ht.1, htn⟩)
  have h_succ_of_not_le (n : ℕ) (ht : t ∈ Ioc (τ 0) (τ (n + 1))) (htn : ¬t ≤ τ n) : ∃ j < n + 1, t ∈ Ioc (τ j) (τ (j + 1)) :=
    ⟨n, n.lt_succ_self, lt_of_not_ge htn, ht.2⟩
  have h_succ (n : ℕ) (ih : t ∈ Ioc (τ 0) (τ n) → ∃ j < n, t ∈ Ioc (τ j) (τ (j + 1))) (ht : t ∈ Ioc (τ 0) (τ (n + 1))) :
      ∃ j < n + 1, t ∈ Ioc (τ j) (τ (j + 1)) := by
    by_cases htn : t ≤ τ n
    · exact h_succ_of_le n ih ht htn
    · exact h_succ_of_not_le n ht htn
  have h_zero (ht : t ∈ Ioc (τ 0) (τ 0)) : ∃ j < 0, t ∈ Ioc (τ j) (τ (j + 1)) := (ht.1.not_ge ht.2).elim
  show ∃ j < n, t ∈ Ioc (τ j) (τ (j + 1))
  induction n with
  | zero => exact h_zero ht
  | succ n ih => exact h_succ n ih ht

open _root_.Set in
/-- (Tau Ceti: `MonotoneOn.notMem_Ioc_of_mem_Ioc_of_ne`) -/
theorem MonotoneOn.notMem_Ioc_add_one {α : Type*} [Preorder α] {τ : ℕ → α}
    {n i j : ℕ} {t : α} (hτ : MonotoneOn τ (Iic n)) (hi : i < n) (hj : j < n)
    (hij : i ≠ j) (ht : t ∈ Ioc (τ j) (τ (j + 1))) : t ∉ Ioc (τ i) (τ (i + 1)) := by
  intro hit
  have h_not_lt : ¬i < j := fun hij => (hit.2.trans (hτ (hij.trans hj) hj.le hij)).not_gt ht.1
  have h_not_gt : ¬j < i := fun hij => (ht.2.trans (hτ (hij.trans hi) hi.le hij)).not_gt hit.1
  show False
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact h_not_lt hij
  · exact h_not_gt hij

open _root_.Set in
/-- An interval with none of the points `s i` inside lies between two neighbours.
(Tau Ceti: `exists_Icc_subset_Icc_castSucc_succ`) -/
theorem Fin.exists_Icc_subset_Icc_castSucc_succ {α : Type*} [LinearOrder α] {N : ℕ}
    {s : Fin (N + 1) → α} {c d : α} (h0 : s 0 ≤ c) (hcd : c < d) (hlast : d ≤ s (Fin.last N))
    (hdisj : ∀ i, s i ∉ Ioo c d) :
    ∃ i : Fin N, Icc c d ⊆ Icc (s i.castSucc) (s i.succ) := by
  let S := Finset.univ.filter fun j : Fin (N + 1) => s j ≤ c
  have hS : S.Nonempty := ⟨0, by simp [S, h0]⟩
  set j := S.max' hS
  have hj : s j ≤ c := (Finset.mem_filter.1 (S.max'_mem hS)).2
  have hjmax : ∀ k, s k ≤ c → k ≤ j := fun k hk => S.le_max' k (by simp [S, hk])
  have hj' (h : j = Fin.last N) : s (Fin.last N) ≤ c := by
    rwa [h] at hj
  have hjlast : j ≠ Fin.last N := by
    intro h
    exact lt_irrefl d (hlast.trans_lt ((hj' h).trans_lt hcd))
  have hlt_1 : (j.castPred hjlast).castSucc < (j.castPred hjlast).succ := Fin.castSucc_lt_succ
  have hlt' : j < (j.castPred hjlast).succ := by
    rwa [Fin.castSucc_castPred] at hlt_1
  have hci : c < s (j.castPred hjlast).succ := by
    by_contra! h
    exact (hjmax _ h).not_gt hlt'
  have hhi : d ≤ s (j.castPred hjlast).succ := by
    by_contra! h
    exact hdisj _ ⟨hci, h⟩
  show ∃ (i : Fin N), Icc c d ⊆ Icc (s i.castSucc) (s i.succ)
  refine ⟨j.castPred hjlast, fun t ht => ⟨?_, ht.2.trans hhi⟩⟩
  rw [Fin.castSucc_castPred]
  exact hj.trans ht.1

end Paclib
