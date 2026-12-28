/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.WithBot
import Mathlib.Order.Directed
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.WithBot`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.WithTop in
/-- (Tau Ceti: `WithTop.exists_le_and_coe_le`) -/
theorem WithTop.exists_le_and_le {α : Type*} [Preorder α] [IsCodirectedOrder α] (x : WithTop α) (a : α) : ∃ b : α, b ≤ a ∧ (b : WithTop α) ≤ x := by
  have h_exists_le_and_le (k : α) : ∃ b : α, b ≤ a ∧ (b : WithTop α) ≤ ↑k := by
    obtain ⟨b, hbk, hba⟩ := exists_le_le k a
    exact ⟨b, hba, coe_le_coe.2 hbk⟩
  show ∃ b : α, b ≤ a ∧ (b : WithTop α) ≤ x
  induction x with
  | top => exact ⟨a, le_rfl, le_top⟩
  | coe k => exact h_exists_le_and_le k

end Paclib
