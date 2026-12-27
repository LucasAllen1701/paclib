/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Group.Pointwise.Finset.Basic`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

open scoped Pointwise in
open _root_.Finset in
/-- (formal-conjectures: `range_add_range`) -/
theorem Finset.range_add_one_add_range_add_one (m n : ℕ) : range (m + 1) + range (n + 1) = range (m + n + 1) := by
  ext k
  simp only [mem_add, mem_range]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ => by omega, fun hk => ⟨min k m, by omega, k - min k m, by omega, by omega⟩⟩

end Paclib
