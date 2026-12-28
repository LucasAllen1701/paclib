/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Preorder.Chain
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Preorder.Finite`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (Tau Ceti: `IsChain.exists_isGreatest`) -/
theorem IsChain.exists_isGreatest {α : Type*} [LE α] [IsTrans α (· ≤ ·)] [Std.Refl (· ≤ · : α → α → Prop)] {s : Set α} (hchain : IsChain (· ≤ ·) s) (hfin : s.Finite) (hne : s.Nonempty) :
    ∃ a, IsGreatest s a := by
  obtain ⟨a, hmax⟩ := hfin.exists_maximal hne
  exact ⟨a, hmax.prop, fun b hb => (hchain.total hb hmax.prop).elim id (hmax.le_of_ge hb)⟩

/-- (Tau Ceti: `IsChain.exists_isLeast`) -/
theorem IsChain.exists_isLeast {α : Type*} [LE α] [IsTrans α (· ≤ ·)] [Std.Refl (· ≤ · : α → α → Prop)] {s : Set α} (hchain : IsChain (· ≤ ·) s) (hfin : s.Finite) (hne : s.Nonempty) :
    ∃ a, IsLeast s a := by
  obtain ⟨a, hmin⟩ := hfin.exists_minimal hne
  exact ⟨a, hmin.prop, fun b hb => (hchain.total hmin.prop hb).elim id (hmin.le_of_le hb)⟩

end Paclib
