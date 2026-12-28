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
  have h_of_le (h : i ≤ p) : p.predAbove (p.succ.succAbove i) = i := by
    rw [succAbove_succ_of_le _ _ h, predAbove_castSucc_of_le _ _ h]
  have h_of_lt (h : p < i) : p.predAbove (p.succ.succAbove i) = i := by
    rw [succAbove_succ_of_lt _ _ h, predAbove_succ_of_le _ _ h.le]
  show p.predAbove (p.succ.succAbove i) = i
  rcases le_or_gt i p with h | h
  · exact h_of_le h
  · exact h_of_lt h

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
  have h_lt_of_castSucc_lt (h : p.castSucc < i) : (p : ℕ) < (i : ℕ) := by
    rwa [lt_def, val_castSucc] at h
  have h_of_castSucc_lt (h : p.castSucc < i) : (p.predAbove i : ℕ) = if (p : ℕ) < i then (i : ℕ) - 1 else (i : ℕ) := by
    rw [predAbove_of_castSucc_lt _ _ h]
    simp [h_lt_of_castSucc_lt h]
  have h_le_of_le_castSucc (h : i ≤ p.castSucc) : (i : ℕ) ≤ (p : ℕ) := by
    rwa [le_def, val_castSucc] at h
  have h_of_le_castSucc (h : i ≤ p.castSucc) : (p.predAbove i : ℕ) = if (p : ℕ) < i then (i : ℕ) - 1 else (i : ℕ) := by
    rw [predAbove_of_le_castSucc _ _ h]
    simp [h_le_of_le_castSucc h]
  show (p.predAbove i : ℕ) = if (p : ℕ) < i then (i : ℕ) - 1 else (i : ℕ)
  rcases lt_or_ge p.castSucc i with h | h
  · exact h_of_castSucc_lt h
  · exact h_of_le_castSucc h

open _root_.Fin in
/-- The embedding that skips `l` has a monotone left inverse on everything but `l`.
(Tau Ceti: `Fin.exists_orderHom_succAbove_eq`) -/
theorem Fin.exists_orderHom_succAbove_eq {m : ℕ} (l : Fin (m + 2)) :
    ∃ ρ : Fin (m + 2) →o Fin (m + 1), ∀ v, v ≠ l → l.succAbove (ρ v) = v := by
  have hv' (v : Fin (m + 2)) (hv : v ≠ last (m + 1)) : v ≠ (last m).succ := by
    rwa [← succ_last] at hv
  have h_of_eq_last (hl : l = last (m + 1)) : ∃ ρ : Fin (m + 2) →o Fin (m + 1), ∀ v, v ≠ l → l.succAbove (ρ v) = v := by
    subst hl
    refine ⟨(last m).predAboveOrderHom, fun v hv => ?_⟩
    rw [← succ_last]
    exact succ_succAbove_predAbove (hv' v hv)
  have h_succAbove_castSucc (hl : ¬l = last (m + 1)) (v : Fin (m + 2)) (hv : v ≠ l) :
      (l.castPred hl).castSucc.succAbove ((l.castPred hl).predAbove v) = v :=
    succAbove_predAbove (p := l.castPred hl) (i := v)
      (by rwa [castSucc_castPred])
  have h_succAbove_predAboveOrderHom (hl : ¬l = last (m + 1)) (v : Fin (m + 2))
      (h_succAbove_castSucc : (l.castPred hl).castSucc.succAbove ((l.castPred hl).predAbove v) = v) :
      l.succAbove ((l.castPred hl).predAboveOrderHom v) = v := by
    rwa [castSucc_castPred] at h_succAbove_castSucc
  have h_of_ne_last (hl : ¬l = last (m + 1)) : ∃ ρ : Fin (m + 2) →o Fin (m + 1), ∀ v, v ≠ l → l.succAbove (ρ v) = v := by
    refine ⟨(l.castPred hl).predAboveOrderHom, fun v hv => ?_⟩
    exact h_succAbove_predAboveOrderHom hl v (h_succAbove_castSucc hl v hv)
  show ∃ ρ : Fin (m + 2) →o Fin (m + 1), ∀ v, v ≠ l → l.succAbove (ρ v) = v
  by_cases hl : l = last (m + 1)
  · exact h_of_eq_last hl
  · exact h_of_ne_last hl

/-- No value of a monotone sequence lies strictly between two consecutive ones.
(Tau Ceti: `notMem_Ioo_castSucc_succ`) -/
theorem Monotone.notMem_Ioo_castSucc_succ {β : Type*} [Preorder β] {n : ℕ} {a : Fin (n + 1) → β}
    (ha : Monotone a) (i : Fin n) (k : Fin (n + 1)) :
    a k ∉ Set.Ioo (a i.castSucc) (a i.succ) := by
  have h_of_le (hki : k ≤ i.castSucc) : a k ∉ Set.Ioo (a i.castSucc) (a i.succ) := fun hk => (ha hki).not_gt hk.1
  have h_of_gt (hki : i.castSucc < k) : a k ∉ Set.Ioo (a i.castSucc) (a i.succ) :=
    fun hk => (ha (Fin.castSucc_lt_iff_succ_le.1 hki)).not_gt hk.2
  show a k ∉ Set.Ioo (a i.castSucc) (a i.succ)
  rcases le_or_gt k i.castSucc with hki | hki
  · exact h_of_le hki
  · exact h_of_gt hki

/-- The interiors of the steps of an antitone sequence do not meet the other steps.
(Tau Ceti: `Antitone.eq_of_mem_Ioo_of_mem_Icc_fin`) -/
theorem Antitone.eq_of_mem_Ioo_of_mem_Icc {α : Type*} [Preorder α] {n : ℕ}
    {a : Fin (n + 1) → α} (ha : Antitone a) {i j : Fin n} {x : α}
    (hi : x ∈ Set.Ioo (a i.succ) (a i.castSucc)) (hj : x ∈ Set.Icc (a j.succ) (a j.castSucc)) :
    i = j := by
  have h_le (i j : Fin n) (hij : i < j) : a j.castSucc ≤ a i.succ := ha (Fin.succ_le_castSucc_iff.2 hij)
  have h_of_lt (hij : i < j) : i = j := absurd hi.1 (hj.2.trans (h_le i j hij)).not_gt
  have h_of_gt (hij : j < i) : i = j := absurd hi.2 ((h_le j i hij).trans hj.1).not_gt
  show i = j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h_of_lt hij
  · rfl
  · exact h_of_gt hij

/-- A strictly antitone sequence of natural numbers falls by at least one in each step.
(Tau Ceti: `StrictAnti.add_sub_le_nat`) -/
theorem StrictAnti.add_sub_le {n : ℕ} {η : Fin n → ℕ} (hη : StrictAnti η) {i j : Fin n}
    (hij : i ≤ j) : η j + ((j : ℕ) - (i : ℕ)) ≤ η i := by
  have h_lt (k : ℕ) (hk : k + 1 < n) : η ⟨k + 1, hk⟩ < η ⟨k, Nat.lt_of_succ_lt hk⟩ := hη (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
  have h_base (hk : (i : ℕ) < n) : η ⟨i, hk⟩ + ((i : ℕ) - i) ≤ η i := by
    simp
  have h_add_sub_le (k x y : ℕ) (hik : (i : ℕ) ≤ k) (h : y < x) (ih : x + (k - i) ≤ η i) : y + (k + 1 - i) ≤ η i := by
    omega
  have h_succ (k : ℕ) (hik : (i : ℕ) ≤ k) (ih : ∀ hk : k < n, η ⟨k, hk⟩ + (k - i) ≤ η i) (hk : k + 1 < n) :
      η ⟨k + 1, hk⟩ + (k + 1 - i) ≤ η i :=
    h_add_sub_le k _ _ hik (h_lt k hk) (ih _)
  have h_forall (k : ℕ) (hik : (i : ℕ) ≤ k) : ∀ hk : k < n, η ⟨k, hk⟩ + (k - i) ≤ η i := by
    induction k, hik using Nat.le_induction with
    | base => exact h_base
    | succ k hik ih => exact h_succ k hik ih
  show η j + ((j : ℕ) - (i : ℕ)) ≤ η i
  exact h_forall j hij j.isLt

/-- A strictly monotone sequence of natural numbers grows by at least one in each step.
(Tau Ceti: `StrictMono.add_sub_le_nat`) -/
theorem StrictMono.add_sub_le {m : ℕ} {η : Fin m → ℕ} (hη : StrictMono η) {i j : Fin m}
    (hij : i ≤ j) : η i + ((j : ℕ) - (i : ℕ)) ≤ η j := by
  have h_rev : η i.rev.rev + ((i.rev : ℕ) - j.rev) ≤ η j.rev.rev :=
    StrictAnti.add_sub_le (hη.comp_strictAnti Fin.rev_strictAnti) (Fin.rev_le_rev.2 hij)
  have h_val_rev_sub : (i.rev : ℕ) - j.rev = j - i := by
    rw [Fin.val_rev, Fin.val_rev]
    omega
  show η i + ((j : ℕ) - (i : ℕ)) ≤ η j
  rw [← h_val_rev_sub]
  simpa only [Fin.rev_rev] using h_rev

/-- A strictly monotone finite sequence of natural numbers extends to all of `ℕ`, as a shift from `m` on.
(Tau Ceti: `StrictMono.exists_strictMono_nat_extending_fin_eventually_add`) -/
theorem StrictMono.exists_strictMono_nat_extension {m : ℕ} {k : Fin m → ℕ} (hk : StrictMono k) :
    ∃ (φ : ℕ → ℕ) (C : ℕ), StrictMono φ ∧ (∀ i : Fin m, φ i.val = k i) ∧
      ∀ n, m ≤ n → φ n = n + C := by
  set C := Finset.univ.sup k + 1 with hC
  set φ : ℕ → ℕ := fun n => if h : n < m then k ⟨n, h⟩ else n + C with hφ
  have h_lt_C (i : Fin m) : k i < C := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  have h_of_lt (a : ℕ) (ha : a < m) : φ a = k ⟨a, ha⟩ := dite_eq_left ha
  have h_of_le (a : ℕ) (ha : m ≤ a) : φ a = a + C := dite_eq_right (not_lt.2 ha)
  have h_lt_of_lt (a b : ℕ) (hab : a < b) (hb : b < m) : φ a < φ b := by
    rw [h_of_lt a (hab.trans hb), h_of_lt b hb]
    exact hk (Fin.mk_lt_mk.2 hab)
  have h_lt_of_lt_of_le (a b : ℕ) (ha : a < m) (hb : m ≤ b) : φ a < φ b := by
    rw [h_of_lt a ha, h_of_le b hb]
    exact (h_lt_C _).trans_le (Nat.le_add_left C b)
  have h_lt_of_le (a b : ℕ) (hab : a < b) (ha : m ≤ a) : φ a < φ b := by
    rw [h_of_le a ha, h_of_le b (ha.trans hab.le)]
    exact Nat.add_lt_add_right hab C
  have h_strictMono : StrictMono φ := by
    intro a b hab
    rcases lt_or_ge b m with hb | hb
    · exact h_lt_of_lt a b hab hb
    rcases lt_or_ge a m with ha | ha
    · exact h_lt_of_lt_of_le a b ha hb
    · exact h_lt_of_le a b hab ha
  show ∃ (φ : ℕ → ℕ) (C : ℕ), StrictMono φ ∧ (∀ i : Fin m, φ i.val = k i) ∧ ∀ n, m ≤ n → φ n = n + C
  exact ⟨φ, C, h_strictMono, fun i => h_of_lt i i.isLt, h_of_le⟩

end Paclib
