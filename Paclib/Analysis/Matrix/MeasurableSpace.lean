/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Analysis.Matrix.MeasurableSpace
import Paclib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Analysis.Matrix.MeasurableSpace`.
-/

namespace Paclib

open _root_.MeasureTheory Set
variable {α : Type*} [MeasurableSpace α]
open scoped _root_.Matrix

/-- (crypto-notes: `Measurable.mulVec`) -/
@[fun_prop] theorem Measurable.mulVec {ι κ : Type*} [Fintype ι] {u : α → ι → ℝ} {A : α → Matrix κ ι ℝ} (hA : Measurable A)
    (hu : Measurable u) : Measurable fun a => A a *ᵥ u a :=
  Measurable.of_eval fun k => Measurable.dotProduct ((measurable_pi_apply (X := fun _ : κ => ι → ℝ) k).comp hA) hu

end Paclib
