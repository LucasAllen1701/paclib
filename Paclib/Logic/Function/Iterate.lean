/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Logic.Function.Iterate`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Function in
/-- If `g` simulates each step of `f` in some number of steps, it simulates every number of steps.
(Tau Ceti: `exists_iterate_of_forall_exists_iterate`) -/
theorem Function.exists_iterate_apply_eq {α β : Type*} {f : α → α} {g : β → β}
    {Φ : α → β} (h : ∀ a, ∃ m, g^[m] (Φ a) = Φ (f a)) (n : ℕ) (a : α) :
    ∃ m, g^[m] (Φ a) = Φ (f^[n] a) := by
  have h_succ (n : ℕ) (ih : ∀ a, ∃ m, g^[m] (Φ a) = Φ (f^[n] a)) (a : α) : ∃ m, g^[m] (Φ a) = Φ (f^[n + 1] a) := by
    obtain ⟨m₁, h₁⟩ := h a
    obtain ⟨m₂, h₂⟩ := ih (f a)
    exact ⟨m₂ + m₁, by rw [Function.iterate_add_apply, h₁, h₂, Function.iterate_succ_apply]⟩
  show ∃ m, g^[m] (Φ a) = Φ (f^[n] a)
  induction n generalizing a with
  | zero => exact ⟨0, rfl⟩
  | succ n ih => exact h_succ n ih a

end Paclib
