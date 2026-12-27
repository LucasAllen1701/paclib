/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.LinearAlgebra.Matrix.Hermitian`.
-/

namespace Paclib

open _root_.Matrix
open scoped ComplexOrder
open RCLike (re)
variable {𝕜 n : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
variable [Fintype n]

/-- (crypto-notes: `IsStarProjection.isHermitian`) -/
theorem IsStarProjection.isHermitian {P : Matrix n n 𝕜} (hP : IsStarProjection P) : P.IsHermitian := hP.isSelfAdjoint

/-- (crypto-notes: `IsStarProjection.mul_self`) -/
theorem IsStarProjection.mul_self {P : Matrix n n 𝕜} (hP : IsStarProjection P) : P * P = P := hP.isIdempotentElem

/-- (crypto-notes: `Matrix.IsHermitian.star_mulVec_dotProduct`) -/
theorem Matrix.IsHermitian.star_mulVec_dotProduct (hA : A.IsHermitian) (u v : n → 𝕜) :
    star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ A *ᵥ v := by
  rw [star_mulVec, hA.eq, dotProduct_mulVec]

end Paclib
