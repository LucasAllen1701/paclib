/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Finite.Extension

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.FieldTheory.Finite.Extension`.
-/

namespace Paclib

open _root_.FiniteField Finset _root_.Polynomial
universe u

/-- A finite field has an extension of every degree. (crypto-notes: `FiniteField.exists_extension`) -/
theorem FiniteField.exists_finrank_eq (K : Type u) [Field K] [Finite K] {n : ℕ} (hn : n ≠ 0) :
    ∃ (E : Type u) (_ : Field E) (_ : Fintype E) (_ : Algebra K E), Module.finrank K E = n := by
  have h_fact_prime_ringChar := Fact.mk (CharP.char_is_prime K (ringChar K))
  have h_neZero := NeZero.mk hn
  show ∃ (E : Type u) (_ : Field E) (_ : Fintype E) (_ : Algebra K E), Module.finrank K E = n
  exact ⟨ULift (Extension K (ringChar K) n), inferInstance, .ofFinite _, inferInstance,
    ULift.moduleEquiv.finrank_eq.trans (finrank_extension K (ringChar K) n)⟩

end Paclib
