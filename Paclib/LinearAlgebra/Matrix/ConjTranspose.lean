/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.LinearAlgebra.Matrix.ConjTranspose`.
-/

namespace Paclib

open _root_.Matrix
open scoped ComplexOrder
open RCLike (re)
variable {ι : Type*}

/-- (crypto-notes: `Shared.Quantum.Kim.gram_submatrix`) -/
theorem Matrix.conjTranspose_submatrix_mul_submatrix {κ : Type*} [Fintype κ] (T : Matrix κ ι ℂ) (τ : κ ≃ κ) (σ : ι ≃ ι) :
    (T.submatrix τ σ)ᴴ * T.submatrix τ σ = (Tᴴ * T).submatrix σ σ := by simp

end Paclib
