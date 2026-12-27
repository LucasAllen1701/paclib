/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Analysis.Matrix.Order

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Analysis.Matrix.Order`.
-/

namespace Paclib

open _root_.Matrix
open scoped ComplexOrder
open RCLike (re)
variable {𝕜 n : Type*} [RCLike 𝕜] {A B : Matrix n n 𝕜}
variable [Fintype n]

omit [Fintype n] in
open scoped MatrixOrder in
/-- (crypto-notes: `Matrix.IsHermitian.of_le`) -/
theorem Matrix.IsHermitian.of_le (hA : A.IsHermitian) (h : A ≤ B) : B.IsHermitian := add_sub_cancel A B ▸ hA.add h.1

end Paclib
