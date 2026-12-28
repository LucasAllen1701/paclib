/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Fin.Basic`.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 4 times in OpenAI SAT) -/
theorem Fin.ne_of_le_of_lt {n c : ℕ} {i j : Fin n} (hi : c ≤ i) (hj : (j : ℕ) < c) : i ≠ j :=
  fun h => (hj.trans_le hi).ne (congrArg Fin.val h).symm

/-- (A5: 2 statements, found 4 times in OpenAI SAT) -/
theorem Fin.not_exists_castAdd_eq_of_le {m n : ℕ} {i : Fin (n + m)} (h : n ≤ i) : ¬∃ j, Fin.castAdd m j = i :=
  fun ⟨j, hj⟩ => (hj ▸ h : n ≤ (Fin.castAdd m j : ℕ)).not_gt j.isLt

open _root_.Fin in
/-- An index of `Fin (n + 2)` that is at least `n` is one of the last two.
(Tau Ceti: `Fin.eq_castSucc_last_or_eq_last`) -/
theorem Fin.eq_castSucc_last_or_eq_last {n : ℕ} {i : Fin (n + 2)} (hi : n ≤ i.val) :
    i = castSucc (last n) ∨ i = last (n + 1) := by
  have h_lt_add_two := i.isLt
  show i = castSucc (last n) ∨ i = last (n + 1)
  simp only [Fin.ext_iff, val_castSucc, val_last]
  omega

open _root_.Fin in
/-- The indices of the form `k.succ.succ` are those above `1`.
(Tau Ceti: `Fin.exists_succ_succ_eq`) -/
theorem Fin.exists_succ_succ_eq {n : ℕ} {j : Fin (n + 2)} :
    (∃ k : Fin n, k.succ.succ = j) ↔ 1 < j := by
  have h_not_one_lt_zero : ¬(1 : Fin (n + 2)) < 0 := by
    simp
  have h_exists_of_one_lt_succ_zero (n : ℕ) (hj : (1 : Fin (n + 1 + 1)) < (0 : Fin (n + 1)).succ) : ∃ k : Fin n, k.succ.succ = (0 : Fin (n + 1)).succ :=
    absurd hj (by simp)
  have h_exists_of_one_lt_succ (j : Fin (n + 1)) (hj : 1 < j.succ) : ∃ (k : Fin n), k.succ.succ = j.succ := by
    cases j using cases with
    | zero => exact h_exists_of_one_lt_succ_zero _ hj
    | succ k => exact ⟨k, rfl⟩
  have h_exists_of_one_lt (hj : 1 < j) : ∃ k : Fin n, k.succ.succ = j := by
    cases j using cases with
    | zero => exact absurd hj h_not_one_lt_zero
    | succ j => exact h_exists_of_one_lt_succ j hj
  show (∃ k : Fin n, k.succ.succ = j) ↔ 1 < j
  exact ⟨by rintro ⟨k, rfl⟩; simp [lt_def], h_exists_of_one_lt⟩

open _root_.Fin in
open _root_.Fin.NatCast in
/-- A natural number strictly between `0` and `n` is not zero in `Fin n`.
(Tau Ceti: `Fin.natCast_ne_zero`) -/
theorem Fin.natCast_ne_zero {n a : ℕ} [NeZero n] (ha : a ≠ 0) (han : a < n) : (a : Fin n) ≠ 0 :=
  natCast_eq_zero.not.2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha) han)

open _root_.Fin in
/-- The value of `1` in `Fin m` is `1`, when `m` is at least two.
(Tau Ceti: `Fin.val_one_of_two_le`) -/
theorem Fin.val_one_of_two_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) : ((1 : Fin m) : ℕ) = 1 := by
  rw [val_one', Nat.mod_eq_of_lt hm]

/-- A function on `Fin (n + 1)` that is invariant under adding one is constant.
(Tau Ceti: `apply_eq_apply_zero_of_add_one`) -/
theorem Fin.apply_eq_apply_zero_of_add_one {β : Type*} {n : ℕ} {f : Fin (n + 1) → β}
    (h : ∀ i, f (i + 1) = f i) (i : Fin (n + 1)) : f i = f 0 := by
  have h_succ (i : Fin n) (ih : f i.castSucc = f 0) : f i.succ = f 0 := by
    rw [← Fin.coeSucc_eq_succ, h, ih]
  show f i = f 0
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact h_succ i ih

/-- If each step `φ k` takes `w k.castSucc` to `w k.succ`, then all steps together take `w 0` to the last value.
(Tau Ceti: `Fin.foldl_comp_apply_of_succ_eq`) -/
theorem Fin.foldl_comp_apply_of_succ_eq {α : Sort*} {l : ℕ} (φ : Fin l → α → α) (w : Fin (l + 1) → α)
    (hw : ∀ k, w k.succ = φ k (w k.castSucc)) :
    Fin.foldl l (fun g k => φ k ∘ g) id (w 0) = w (Fin.last l) := by
  have h_succ (l : ℕ)
      (ih : ∀ (φ : Fin l → α → α) (w : Fin (l + 1) → α), (∀ (k : Fin l), w k.succ = φ k (w k.castSucc)) →
        Fin.foldl l (fun g k => φ k ∘ g) id (w 0) = w (Fin.last l)) (φ : Fin (l + 1) → α → α) (w : Fin (l + 1 + 1) → α)
      (hw : ∀ (k : Fin (l + 1)), w k.succ = φ k (w k.castSucc)) :
      Fin.foldl (l + 1) (fun g k => φ k ∘ g) id (w 0) = w (Fin.last (l + 1)) := by
    rw [Fin.foldl_succ_last, Function.comp_apply, ← Fin.castSucc_zero,
      ih (fun k => φ k.castSucc) (fun k => w k.castSucc)
        (fun k => by simpa only [Fin.succ_castSucc] using hw k.castSucc),
      ← hw, Fin.succ_last]
  show Fin.foldl l (fun g k => φ k ∘ g) id (w 0) = w (Fin.last l)
  induction l with
  | zero => rfl
  | succ l ih => exact h_succ l ih φ w hw

end Paclib
