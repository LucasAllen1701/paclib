/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2026 Chris Henson.
-/
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.GroupTheory.GroupAction.Defs`.

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

open _root_.Equiv MulAction
variable {A X : Type*} [Group A] [MulAction A X]

/-- (crypto-notes: `PermGroups.inv_mul_mem_stabilizer`) -/
theorem inv_mul_mem_stabilizer_iff {g h : A} {p : X} : g⁻¹ * h ∈ stabilizer A p ↔ h • p = g • p := by
  rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]

open scoped Pointwise in
/-- (CSLib: `MulAction.set_mem_fixedPoints_iff`) -/
theorem MulAction.mem_fixedPoints_set_iff {G α : Type*} [Group G] [MulAction G α] {s : Set α} :
    s ∈ MulAction.fixedPoints G (Set α) ↔ ∀ g : G, g • s ⊆ s :=
  ⟨fun h g => (h g).subset, fun h g => (h g).antisymm (Set.subset_smul_set_iff.2 (h g⁻¹))⟩

end Paclib
