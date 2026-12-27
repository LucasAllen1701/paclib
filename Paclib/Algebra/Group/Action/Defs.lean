/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Algebra.Group.Action.Defs

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Algebra.Group.Action.Defs`.
-/

namespace Paclib

open _root_.Equiv MulAction
variable {A X : Type*} [Group A] [MulAction A X]

/-- (crypto-notes: `PermGroups.smul_eq_of_smul_eq`) -/
theorem smul_eq_of_smul_eq {a b c : A} {p q : X} (ha : a • p = q) (hb : b • p = c • p) : (a * b⁻¹ * c) • p = q := by
  rw [mul_smul, ← hb, ← mul_smul]; simpa

end Paclib
