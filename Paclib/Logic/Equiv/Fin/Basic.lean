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
  have h_val_succAbove (p : Fin (n + 1)) : (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else (i : ℕ) + 1 :=
    apply_ite Fin.val _ _ _
  have h_self : Equiv.swap i.castSucc i.succ (i.castSucc.succAbove i) = i.succ.succAbove i := by
    simp
  have h_val_ne (hik : i ≠ k) : (i : ℕ) ≠ k := val_ne_of_ne hik
  have h_ite_eq (hik : (i : ℕ) ≠ k) : (if (i : ℕ) < k then (i : ℕ) else (i : ℕ) + 1) = if (i : ℕ) < (k : ℕ) + 1 then (i : ℕ) else (i : ℕ) + 1 := by
    split_ifs <;> omega
  have h_succAbove_castSucc (hik : i ≠ k) : k.castSucc.succAbove i = k.succ.succAbove i := by
    ext
    simp only [h_val_succAbove, val_castSucc, val_succ]
    exact h_ite_eq (h_val_ne hik)
  have h_ne_castSucc (hik : i ≠ k) : k.succ.succAbove i ≠ k.castSucc := by
    rw [← succAbove_succ_self]
    exact fun h => hik (succAbove_right_injective h)
  have h_ne_succ (hik : i ≠ k) : k.succ.succAbove i ≠ k.succ := succAbove_ne _ _
  have h_of_ne (hik : i ≠ k) : Equiv.swap k.castSucc k.succ (k.castSucc.succAbove i) = k.succ.succAbove i := by
    rw [h_succAbove_castSucc hik, Equiv.swap_apply_of_ne_of_ne (h_ne_castSucc hik) (h_ne_succ hik)]
  show Equiv.swap k.castSucc k.succ (k.castSucc.succAbove i) = k.succ.succAbove i
  rcases eq_or_ne i k with rfl | hik
  · exact h_self
  · exact h_of_ne hik

end Paclib
