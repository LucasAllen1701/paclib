/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.GroupTheory.GroupAction.Defs`.
-/

namespace Paclib

open _root_.Equiv MulAction
variable {A X : Type*} [Group A] [MulAction A X]

/-- (crypto-notes: `PermGroups.inv_mul_mem_stabilizer`) -/
theorem inv_mul_mem_stabilizer_iff {g h : A} {p : X} : g⁻¹ * h ∈ stabilizer A p ↔ h • p = g • p := by
  rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]

end Paclib
