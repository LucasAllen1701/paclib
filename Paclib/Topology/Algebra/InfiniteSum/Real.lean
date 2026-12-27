/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Topology.Algebra.InfiniteSum.Real`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

open _root_.Filter in
/-- (formal-conjectures: `not_summable_subtype_iff_tendsto_sum_indicator`) -/
theorem Real.not_summable_subtype_iff {s : Set ℕ} {f : ℕ → ℝ} (hf : ∀ n ∈ s, 0 ≤ f n) :
    ¬Summable (fun n : s => f n) ↔ Tendsto (fun n => ∑ k ∈ Finset.range n, s.indicator f k) atTop atTop := by
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => Set.indicator_nonneg hf n, ← summable_subtype_iff_indicator]
  rfl

end Paclib
