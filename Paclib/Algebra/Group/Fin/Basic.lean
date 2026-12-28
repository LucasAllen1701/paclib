/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic
import Paclib.Data.Fin.Basic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.Group.Fin.Basic`.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: 2 statements, found 4 times in OpenAI VP ≠ VNP) -/
theorem Fin.ofNat_add_one {n : ℕ} [NeZero n] (k : ℕ) : Fin.ofNat n k + 1 = Fin.ofNat n (k + 1) := by
  ext
  simp [Fin.val_add]

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem Fin.sub_one_ne_left {n : ℕ} [NeZero n] (hn : 1 < n) (k : Fin n) : k - 1 ≠ k := by
  have h_one_ne_zero : (1 : Fin n) ≠ 0 := by simp [Fin.ext_iff, Nat.mod_eq_of_lt hn]
  show k - 1 ≠ k
  exact mt sub_eq_self.1 h_one_ne_zero

open _root_.Fin in
/-- `Fin.castSucc` commutes with adding one, off the last index.
(Tau Ceti: `Fin.castSucc_add_one_of_ne_last`) -/
theorem Fin.castSucc_add_one_of_ne_last {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ last n) :
    castSucc (i + 1) = castSucc i + 1 := by
  simp [Fin.ext_iff, val_add_one, hi]

open _root_.Fin in
/-- `Fin.castSucc` commutes with subtracting one, off `0`.
(Tau Ceti: `Fin.castSucc_sub_one_of_ne_zero`) -/
theorem Fin.castSucc_sub_one_of_ne_zero {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ 0) :
    castSucc (i - 1) = castSucc i - 1 := by
  simp [Fin.ext_iff, coe_sub_one, hi]

open _root_.Fin in
/-- In `Fin (n + 1)`, one before `0` is the last index.
(Tau Ceti: `Fin.zero_sub_one_eq_last`) -/
theorem Fin.zero_sub_one {n : ℕ} : (0 : Fin (n + 1)) - 1 = last n :=
  (eq_sub_of_add_eq (last_add_one n)).symm

open _root_.Fin in
/-- One before `i.succ` is `i.castSucc`.
(Tau Ceti: `Fin.succ_sub_one_eq_castSucc`) -/
theorem Fin.succ_sub_one {n : ℕ} (i : Fin n) : i.succ - 1 = castSucc i :=
  (eq_sub_of_add_eq coeSucc_eq_succ).symm

/-- Adding one moves every index, when there are at least two.
(Tau Ceti: `add_one_ne_self`) -/
theorem Fin.add_one_ne_left {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  have h_val_one : ((1 : Fin n) : ℕ) = 1 := Fin.val_one_of_two_le hn
  have h_one_ne_zero : (1 : Fin n) ≠ 0 := fun h => Nat.one_ne_zero (by rw [← h_val_one, h, Fin.val_zero])
  show i + 1 ≠ i
  exact fun h => h_one_ne_zero (add_left_cancel (a := i) (by rw [h, add_zero]))

end Paclib
