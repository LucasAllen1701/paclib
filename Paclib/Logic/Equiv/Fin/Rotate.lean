/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Logic.Equiv.Fin.Rotate`.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 2 times in OpenAI VP ≠ VNP) -/
theorem Fin.coe_finRotate_symm_zero {n : ℕ} [NeZero n] : ((finRotate n).symm 0 : ℕ) = n - 1 := by
  have h_finRotate_add_one_symm_zero (m : ℕ) : (finRotate (m + 1)).symm 0 = Fin.last m := (Equiv.symm_apply_eq _).2 finRotate_last.symm
  show ((finRotate n).symm 0 : ℕ) = n - 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact congrArg Fin.val (h_finRotate_add_one_symm_zero m)

/-- The value of a rotation, for every `n`: the last index goes to `0`, and the others go up by one.
(Tau Ceti: `Fin.coe_finRotate_eq_ite`) -/
theorem Fin.coe_finRotate_eq_ite {n : ℕ} (i : Fin n) :
    (finRotate n i : ℕ) = if (i : ℕ) + 1 = n then 0 else (i : ℕ) + 1 := by
  have h_succ (m : ℕ) (i : Fin (m + 1)) : (finRotate (m + 1) i : ℕ) = if (i : ℕ) + 1 = m + 1 then 0 else (i : ℕ) + 1 := by
    rw [coe_finRotate]
    simp [Fin.ext_iff]
  show (finRotate n i : ℕ) = if (i : ℕ) + 1 = n then 0 else (i : ℕ) + 1
  cases n with
  | zero => exact i.elim0
  | succ m => exact h_succ m i

open _root_.Fin in
/-- Reversing after a rotation is an involution.
(Tau Ceti: `Fin.finRotate_rev_finRotate_rev`) -/
theorem Fin.finRotate_rev_finRotate_rev {n : ℕ} (i : Fin n) :
    finRotate n (finRotate n i.rev).rev = i := by
  have h_val_lt : (i : ℕ) < n := i.isLt
  show finRotate n (finRotate n i.rev).rev = i
  ext
  rw [coe_finRotate_eq_ite, val_rev, coe_finRotate_eq_ite, val_rev]
  split_ifs <;> omega

open _root_.Fin in
/-- Rotating `k` times adds `k` modulo `n`.
(Tau Ceti: `Fin.coe_finRotate_pow`) -/
theorem Fin.coe_finRotate_pow {n : ℕ} (k : ℕ) (c : Fin n) :
    ((finRotate n ^ k) c : ℕ) = (c + k) % n := by
  have h_zero : ((finRotate n ^ 0) c : ℕ) = (c + 0) % n := by
    simp [Nat.mod_eq_of_lt c.isLt]
  have h_neZero : NeZero n := ⟨Nat.pos_iff_ne_zero.mp c.pos⟩
  have h_succ : ∀ (k : ℕ), ↑((finRotate n ^ k) c) = (↑c + k) % n → ↑((finRotate n ^ (k + 1)) c) = (↑c + (k + 1)) % n := by
    intro k ih
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, val_add, ih, val_one',
      ← Nat.add_mod, ← add_assoc]
  show ((finRotate n ^ k) c : ℕ) = (c + k) % n
  induction k with
  | zero => exact h_zero
  | succ k ih => exact h_succ k ih

/-- The rotation sends `i.castSucc` to `i.succ`.
(Tau Ceti: `Fin.finRotate_castSucc`) -/
theorem Fin.finRotate_castSucc {n : ℕ} (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

open _root_.Fin in
/-- The inverse rotation sends `k.succ` to `k.castSucc`.
(Tau Ceti: `Fin.finRotate_symm_succ`) -/
theorem Fin.finRotate_symm_succ {m : ℕ} (k : Fin m) :
    (finRotate (m + 1)).symm k.succ = k.castSucc :=
  (finRotate _).symm_apply_eq.mpr (finRotate_castSucc k).symm

open _root_.Fin in
/-- The rotation of `Fin (n + 1)` at `i.succ`, from the rotation of `Fin n`: it skips the value `i.succ`.
(Tau Ceti: `Fin.finRotate_succ_eq_succ_succAbove`) -/
theorem Fin.finRotate_succ_eq_succ_succAbove {n : ℕ} (i : Fin n) :
    finRotate (n + 1) i.succ = i.succ.succAbove (finRotate n i) := by
  have h_val_succAbove : (i.succ.succAbove (finRotate n i) : ℕ) = if (finRotate n i : ℕ) < i.succ then (finRotate n i : ℕ) else finRotate n i + 1 :=
    apply_ite Fin.val _ _ _
  show finRotate (n + 1) i.succ = i.succ.succAbove (finRotate n i)
  ext
  rw [h_val_succAbove, coe_finRotate_eq_ite, coe_finRotate_eq_ite, val_succ]
  split_ifs <;> omega

open _root_.Fin in
/-- Off `i`, the rotations of `Fin n` and `Fin (n + 1)` agree after the embedding that skips `i.succ`.
(Tau Ceti: `Fin.finRotate_succ_succAbove_of_ne`) -/
theorem Fin.finRotate_succ_succAbove_of_ne {n : ℕ} {i k : Fin n} (hk : k ≠ i) :
    finRotate (n + 1) (i.succ.succAbove k) = i.succ.succAbove (finRotate n k) := by
  have h_val_succAbove (l : Fin n) : (i.succ.succAbove l : ℕ) = if (l : ℕ) < i.succ then (l : ℕ) else l + 1 :=
    apply_ite Fin.val _ _ _
  have h_val_ne : (k : ℕ) ≠ i := val_ne_of_ne hk
  have h_val_lt : (i : ℕ) < n := i.isLt
  have h_val_lt' : (k : ℕ) < n := k.isLt
  show finRotate (n + 1) (i.succ.succAbove k) = i.succ.succAbove (finRotate n k)
  ext
  rw [h_val_succAbove, coe_finRotate_eq_ite, coe_finRotate_eq_ite, h_val_succAbove, val_succ]
  split_ifs <;> omega

end Paclib
