/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Fin.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Fin in
/-- `p.predAbove` undoes the embedding that skips `p.succ`.
(Tau Ceti: `Fin.predAbove_succ_succAbove`) -/
theorem Fin.predAbove_succAbove_succ {n : ℕ} (p i : Fin n) : p.predAbove (p.succ.succAbove i) = i := by
  rcases le_or_gt i p with h | h
  · rw [succAbove_succ_of_le _ _ h, predAbove_castSucc_of_le _ _ h]
  · rw [succAbove_succ_of_lt _ _ h, predAbove_succ_of_le _ _ h.le]

open _root_.Fin in
/-- Skipping a value never moves an index down.
(Tau Ceti: `Fin.castSucc_le_succAbove`) -/
theorem Fin.castSucc_le_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    i.castSucc ≤ p.succAbove i := by
  rw [succAbove]
  split_ifs
  · exact le_rfl
  · exact castSucc_le_succ i

open _root_.Fin in
/-- The value of `p.predAbove i`: it goes down by one exactly above `p`.
(Tau Ceti: `Fin.val_predAbove`) -/
theorem Fin.val_predAbove {n : ℕ} (p : Fin n) (i : Fin (n + 1)) :
    (p.predAbove i : ℕ) = if (p : ℕ) < i then (i : ℕ) - 1 else (i : ℕ) := by
  rcases lt_or_ge p.castSucc i with h | h
  · rw [predAbove_of_castSucc_lt _ _ h]
    rw [lt_def, val_castSucc] at h
    simp [h]
  · rw [predAbove_of_le_castSucc _ _ h]
    rw [le_def, val_castSucc] at h
    simp [h]

open _root_.Fin in
/-- The embedding that skips `l` has a monotone left inverse on everything but `l`.
(Tau Ceti: `Fin.exists_orderHom_succAbove_eq`) -/
theorem Fin.exists_orderHom_succAbove_eq {m : ℕ} (l : Fin (m + 2)) :
    ∃ ρ : Fin (m + 2) →o Fin (m + 1), ∀ v, v ≠ l → l.succAbove (ρ v) = v := by
  by_cases hl : l = last (m + 1)
  · subst hl
    refine ⟨(last m).predAboveOrderHom, fun v hv => ?_⟩
    rw [← succ_last] at hv ⊢
    exact succ_succAbove_predAbove hv
  · refine ⟨(l.castPred hl).predAboveOrderHom, fun v hv => ?_⟩
    have := succAbove_predAbove (p := l.castPred hl) (i := v)
      (by rwa [castSucc_castPred])
    rwa [castSucc_castPred] at this

/-- No value of a monotone sequence lies strictly between two consecutive ones.
(Tau Ceti: `notMem_Ioo_castSucc_succ`) -/
theorem Monotone.notMem_Ioo_castSucc_succ {β : Type*} [Preorder β] {n : ℕ} {a : Fin (n + 1) → β}
    (ha : Monotone a) (i : Fin n) (k : Fin (n + 1)) :
    a k ∉ Set.Ioo (a i.castSucc) (a i.succ) := by
  intro hk
  by_cases hki : k ≤ i.castSucc
  · exact (not_lt_of_ge (ha hki)) hk.1
  · have hik : i.succ ≤ k := by
      simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc] at hki ⊢
      omega
    exact (not_lt_of_ge (ha hik)) hk.2

/-- The interiors of the steps of an antitone sequence do not meet the other steps.
(Tau Ceti: `Antitone.eq_of_mem_Ioo_of_mem_Icc_fin`) -/
theorem Antitone.eq_of_mem_Ioo_of_mem_Icc {α : Type*} [Preorder α] {n : ℕ}
    {a : Fin (n + 1) → α} (ha : Antitone a) {i j : Fin n} {x : α}
    (hi : x ∈ Set.Ioo (a i.succ) (a i.castSucc)) (hj : x ∈ Set.Icc (a j.succ) (a j.castSucc)) :
    i = j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd (hj.2.trans (ha (Fin.succ_le_castSucc_iff.2 hij))) (not_le_of_gt hi.1)
  · rfl
  · exact absurd ((ha (Fin.succ_le_castSucc_iff.2 hij)).trans hj.1) (not_le_of_gt hi.2)

/-- A strictly antitone sequence of natural numbers falls by at least one in each step.
(Tau Ceti: `StrictAnti.add_sub_le_nat`) -/
theorem StrictAnti.add_sub_le {n : ℕ} {η : Fin n → ℕ} (hη : StrictAnti η) {i j : Fin n}
    (hij : i ≤ j) : η j + ((j : ℕ) - (i : ℕ)) ≤ η i := by
  obtain ⟨j, hj⟩ := j
  simp only [Fin.le_def] at hij
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hik ih => grind [hη (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hj⟩ by simp)]

/-- A strictly monotone sequence of natural numbers grows by at least one in each step.
(Tau Ceti: `StrictMono.add_sub_le_nat`) -/
theorem StrictMono.add_sub_le {m : ℕ} {η : Fin m → ℕ} (hη : StrictMono η) {i j : Fin m}
    (hij : i ≤ j) : η i + ((j : ℕ) - (i : ℕ)) ≤ η j := by
  have h := StrictAnti.add_sub_le (hη.comp_strictAnti Fin.rev_strictAnti) (Fin.rev_le_rev.mpr hij)
  have := Fin.le_def.mp hij
  have := j.isLt
  simp only [Function.comp_apply, Fin.rev_rev, Fin.val_rev] at h
  omega

/-- A strictly monotone finite sequence of natural numbers extends to all of `ℕ`, as a shift from `m` on.
(Tau Ceti: `StrictMono.exists_strictMono_nat_extending_fin_eventually_add`) -/
theorem StrictMono.exists_strictMono_nat_extension {m : ℕ} {k : Fin m → ℕ} (hk : StrictMono k) :
    ∃ (φ : ℕ → ℕ) (C : ℕ), StrictMono φ ∧ (∀ i : Fin m, φ i.val = k i) ∧
      ∀ n, m ≤ n → φ n = n + C := by
  let C := Finset.univ.sup k + 1
  let φ : ℕ → ℕ := fun n => if h : n < m then k ⟨n, h⟩ else n + C
  refine ⟨φ, C, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp only [φ]
    by_cases ha : a < m
    · by_cases hb : b < m
      · rw [dite_eq_left ha, dite_eq_left hb]
        exact hk (Fin.lt_def.mpr hab)
      · rw [dite_eq_left ha, dite_eq_right hb]
        have hle_sup : k ⟨a, ha⟩ ≤ Finset.univ.sup k :=
          Finset.le_sup (f := k) (Finset.mem_univ (⟨a, ha⟩ : Fin m))
        exact (Nat.lt_succ_of_le hle_sup).trans_le (Nat.le_add_left C b)
    · by_cases hb : b < m
      · exact (ha (hab.trans hb)).elim
      · rw [dite_eq_right ha, dite_eq_right hb]
        exact Nat.add_lt_add_right hab C
  · intro i
    simp [φ, i.isLt]
  · intro n hn
    simp [φ, Nat.not_lt.mpr hn]

end Paclib
