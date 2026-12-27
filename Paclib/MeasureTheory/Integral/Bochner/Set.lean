/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.MeasureTheory.Integral.Bochner.Set`.
-/

namespace Paclib

open _root_.MeasureTheory Set
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- (crypto-notes: `MeasureTheory.integral_ite_one`) -/
theorem MeasureTheory.integral_ite_one_zero {p : α → Prop} [DecidablePred p] (hp : MeasurableSet {a | p a}) :
    ∫ a, (if p a then (1 : ℝ) else 0) ∂μ = μ.real {a | p a} := by
  rw [← integral_indicator_one hp]; simp [Set.indicator]

end Paclib
