/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Analysis.Matrix.PosDef
import Paclib.Analysis.Matrix.Spectrum

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Analysis.Matrix.PosDef`.
-/

namespace Paclib

open _root_.Matrix
open scoped ComplexOrder
open RCLike (re)
variable {𝕜 n : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
variable [Fintype n] [DecidableEq n]

/-- (crypto-notes: `Matrix.PosSemidef.eigenvalues_le_re_trace`) -/
theorem Matrix.PosSemidef.eigenvalues_le_re_trace (hA : A.PosSemidef) (i : n) : hA.1.eigenvalues i ≤ re A.trace :=
  Matrix.IsHermitian.sum_univ_eigenvalues hA.1 ▸ Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

end Paclib
