/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.SuccPred.Fin
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.SuccPred.Fin`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- The order successor in `Fin n` adds one below the last index.
(Tau Ceti: `Fin.val_orderSucc_of_lt`) -/
theorem Fin.val_orderSucc_of_lt {n : ℕ} {i : Fin n} (h : (i : ℕ) + 1 < n) :
    ((Order.succ i : Fin n) : ℕ) = (i : ℕ) + 1 := by
  have h_exists_eq_add_one : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h_exists_eq_castSucc (m : ℕ) (i : Fin (m + 1)) (h : (i : ℕ) + 1 < m + 1) : ∃ j : Fin m, i = j.castSucc :=
    ⟨⟨(i : ℕ), by omega⟩, by ext; simp⟩
  show ((Order.succ i : Fin n) : ℕ) = (i : ℕ) + 1
  obtain ⟨m, rfl⟩ := h_exists_eq_add_one
  obtain ⟨j, rfl⟩ := h_exists_eq_castSucc m i h
  simp

open _root_.Fin in
/-- The order successor in `Fin n` fixes the last index.
(Tau Ceti: `Fin.orderSucc_eq_self_of_not_lt`) -/
theorem Fin.orderSucc_eq_self_of_not_lt {n : ℕ} {i : Fin n} (h : ¬(i : ℕ) + 1 < n) :
    (Order.succ i : Fin n) = i := by
  have h_val_le (b : Fin n) : (b : ℕ) ≤ i := Nat.le_of_lt_succ (b.isLt.trans_le (not_lt.1 h))
  show (Order.succ i : Fin n) = i
  exact IsMax.succ_eq fun b _ => le_def.2 (h_val_le b)

end Paclib
