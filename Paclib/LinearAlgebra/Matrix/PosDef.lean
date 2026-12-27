/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.LinearAlgebra.Matrix.PosDef`.
-/

namespace Paclib

section

open _root_.Matrix
open scoped ComplexOrder
open RCLike (re)
variable {𝕜 n : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
variable [Fintype n]

/-- (crypto-notes: `Matrix.PosSemidef.re_trace_nonneg`) -/
theorem Matrix.PosSemidef.re_trace_nonneg (hA : A.PosSemidef) : 0 ≤ re A.trace := (RCLike.nonneg_iff.1 hA.trace_nonneg).1

/-- (crypto-notes: `Matrix.PosSemidef.of_re_dotProduct_nonneg`) -/
theorem Matrix.PosSemidef.of_re_dotProduct_nonneg (hA : A.IsHermitian) (h : ∀ v, 0 ≤ re (star v ⬝ᵥ A *ᵥ v)) :
    A.PosSemidef :=
  .of_dotProduct_mulVec_nonneg hA fun v => RCLike.nonneg_iff.2 ⟨h v, hA.im_star_dotProduct_mulVec_self v⟩

/-- (crypto-notes: `Matrix.PosDef.of_re_dotProduct_pos`) -/
theorem Matrix.PosDef.of_re_dotProduct_pos (hA : A.IsHermitian) (h : ∀ v, v ≠ 0 → 0 < re (star v ⬝ᵥ A *ᵥ v)) : A.PosDef :=
  .of_dotProduct_mulVec_pos hA fun v hv => RCLike.pos_iff.2 ⟨h v hv, hA.im_star_dotProduct_mulVec_self v⟩

end

section

open _root_.Matrix
open scoped ComplexOrder
open RCLike (re)
variable {𝕜 n : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
variable [Fintype n] [DecidableEq n]

/-- (crypto-notes: `Matrix.PosDef.isUnit_det`) -/
theorem Matrix.PosDef.isUnit_det (hA : A.PosDef) : IsUnit A.det := hA.det_pos.ne'.isUnit

end

end Paclib
