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
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin m, i = j.castSucc := ⟨⟨(i : ℕ), by omega⟩, by ext; simp⟩
  simp

open _root_.Fin in
/-- The order successor in `Fin n` fixes the last index.
(Tau Ceti: `Fin.orderSucc_eq_self_of_not_lt`) -/
theorem Fin.orderSucc_eq_self_of_not_lt {n : ℕ} {i : Fin n} (h : ¬(i : ℕ) + 1 < n) :
    (Order.succ i : Fin n) = i :=
  IsMax.succ_eq fun b _ => le_def.2 (by have := b.isLt; have := i.isLt; omega)

end Paclib
