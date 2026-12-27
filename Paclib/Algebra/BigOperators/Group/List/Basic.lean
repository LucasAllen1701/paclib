/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Algebra.BigOperators.Group.List.Basic`.
-/

namespace Paclib

/-- (crypto-notes: `ProofSystems.sum_map_one`) -/
theorem List.sum_map_one {α : Type*} (l : List α) : (l.map fun _ => 1).sum = l.length := by
  simp

end Paclib
