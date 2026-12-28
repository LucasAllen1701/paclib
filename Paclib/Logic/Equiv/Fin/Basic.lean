/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Logic.Equiv.Fin.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Fin in
/-- The swap of two neighbours turns the embedding that skips the first into the one that skips the second.
(Tau Ceti: `Fin.swap_castSucc_succ_succAbove`) -/
theorem Fin.swap_castSucc_succ_succAbove {n : ℕ} (k i : Fin n) :
    Equiv.swap k.castSucc k.succ (k.castSucc.succAbove i) = k.succ.succAbove i := by
  have val_succAbove : ∀ {n : ℕ} (p : Fin (n + 1)) (i : Fin n),
      (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else (i : ℕ) + 1 :=
    fun p i => apply_ite Fin.val _ _ _
  rcases eq_or_ne i k with rfl | hik
  · simp
  have h : k.castSucc.succAbove i = k.succ.succAbove i := by
    ext
    simp only [val_succAbove, val_castSucc, val_succ]
    rw [Ne, Fin.ext_iff] at hik
    split_ifs <;> omega
  rw [h, Equiv.swap_apply_of_ne_of_ne]
  · rw [← succAbove_succ_self]
    exact fun h' => hik (succAbove_right_injective h')
  · rw [← h, ← succAbove_castSucc_self]
    exact fun h' => hik (succAbove_right_injective h')

end Paclib
