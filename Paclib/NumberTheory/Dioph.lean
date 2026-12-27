/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.NumberTheory.Dioph

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.NumberTheory.Dioph`.
-/

namespace Paclib

/-- (crypto-notes: `Complexity.Diophantine.diophFn_const`) -/
theorem Dioph.diophFn_const {α : Type} (c : ℕ) : Dioph.DiophFn fun _ : α → ℕ => c := Dioph.const_dioph c

end Paclib
