/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.MeasureTheory.Constructions.BorelSpace.Basic`.
-/

namespace Paclib

open _root_.MeasureTheory Set
variable {α : Type*} [MeasurableSpace α]
open scoped _root_.Matrix

/-- (crypto-notes: `Measurable.dotProduct`) -/
@[fun_prop] theorem Measurable.dotProduct {ι : Type*} [Fintype ι] {u v : α → ι → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a => u a ⬝ᵥ v a := by
  unfold _root_.dotProduct; fun_prop

end Paclib
