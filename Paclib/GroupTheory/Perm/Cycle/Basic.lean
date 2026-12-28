/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.Perm.Cycle.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- As long as the powers of `σ` carry `c` neither to `a` nor to `b`, the powers of `swap a b * σ` carry `c` where those of `σ` do.
(Tau Ceti: `pow_swap_mul_apply_of_lt`) -/
theorem Equiv.Perm.swap_mul_pow_apply_of_lt {α : Type*} [DecidableEq α] {σ : Equiv.Perm α} {a b c : α} {n : ℕ}
    (h : ∀ i, 0 < i → i < n → (σ ^ i) c ≠ a ∧ (σ ^ i) c ≠ b) {i : ℕ} (hi : i < n) : ((Equiv.swap a b * σ) ^ i) c = (σ ^ i) c := by
  have h_succ (i : ℕ) (ih : i < n → ((Equiv.swap a b * σ) ^ i) c = (σ ^ i) c) (hi : i + 1 < n) :
      ((Equiv.swap a b * σ) ^ (i + 1)) c = (σ ^ (i + 1)) c := by
    rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hi), Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply σ, ← pow_succ']
    exact Equiv.swap_apply_of_ne_of_ne (h (i + 1) i.succ_pos hi).1 (h (i + 1) i.succ_pos hi).2
  show ((Equiv.swap a b * σ) ^ i) c = (σ ^ i) c
  induction i with
  | zero => rfl
  | succ i ih => exact h_succ i ih hi

/-- If `σ ^ n` is the first power of `σ` that carries `c` to `b`, and none before it carries `c` to `a`, then `(swap a b * σ) ^ n`
carries `c` to `a`. (Tau Ceti: `pow_swap_mul_apply_eq`) -/
theorem Equiv.Perm.swap_mul_pow_apply_eq {α : Type*} [DecidableEq α] {σ : Equiv.Perm α} {a b c : α} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ i, 0 < i → i < n → (σ ^ i) c ≠ a ∧ (σ ^ i) c ≠ b) (hb : (σ ^ n) c = b) : ((Equiv.swap a b * σ) ^ n) c = a := by
  have h_pred_lt : n - 1 < n := Nat.sub_one_lt hn
  have h_apply_pow : σ ((σ ^ (n - 1)) c) = b := by rw [← Equiv.Perm.mul_apply, mul_pow_sub_one hn, hb]
  show ((Equiv.swap a b * σ) ^ n) c = a
  rw [← mul_pow_sub_one hn, Equiv.Perm.mul_apply, Equiv.Perm.swap_mul_pow_apply_of_lt h h_pred_lt, Equiv.Perm.mul_apply, h_apply_pow,
    Equiv.swap_apply_right]

/-- Multiplying by the transposition of two points in different cycles joins their cycles.
(Tau Ceti: `sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle`) -/
theorem Equiv.Perm.sameCycle_swap_mul_of_not_sameCycle {α : Type*} [DecidableEq α] {σ : Equiv.Perm α} {a b : α} (hb : b ∈ Function.periodicPts σ) (h : ¬σ.SameCycle a b) :
    (Equiv.swap a b * σ).SameCycle a b := by
  have h_ne (i : ℕ) : (σ ^ i) b ≠ a := fun hi => h (Equiv.Perm.SameCycle.symm ⟨i, by simpa using hi⟩)
  have h_pow_ne (i : ℕ) (h_pos : 0 < i) (hi : i < Function.minimalPeriod σ b) : (σ ^ i) b ≠ a ∧ (σ ^ i) b ≠ b :=
    ⟨h_ne i, Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod h_pos.ne' hi⟩
  have h_pow_eq : ((Equiv.swap a b * σ) ^ Function.minimalPeriod σ b) b = a :=
    Equiv.Perm.swap_mul_pow_apply_eq (Function.minimalPeriod_pos_of_mem_periodicPts hb).ne' h_pow_ne (Function.isPeriodicPt_minimalPeriod σ b)
  show (Equiv.swap a b * σ).SameCycle a b
  exact Equiv.Perm.SameCycle.symm ⟨Function.minimalPeriod σ b, by simpa using h_pow_eq⟩

end Paclib
