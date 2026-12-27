/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.MeasureTheory.Function.L1Space.Integrable`.
-/

namespace Paclib

open _root_.MeasureTheory Set
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}

/-- (crypto-notes: `MeasureTheory.Integrable.of_abs_le`) -/
theorem MeasureTheory.Integrable.of_measurable_of_abs_le (hg : Integrable g μ) (hf : Measurable f) (h : ∀ a, |f a| ≤ g a) : Integrable f μ :=
  hg.mono' hf.aestronglyMeasurable (.of_forall h)

end Paclib
