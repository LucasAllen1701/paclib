/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2026 Ching-Tsun Chou.
-/
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Set.Finite.Lattice`

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- The infinite pigeonhole principle on a set. (CSLib: `infinite_pigeonhole_principle`) -/
theorem Set.Infinite.exists_infinite_inter_preimage {α β : Type*} [Finite β] {s : Set α} (hs : s.Infinite) (f : α → β) :
    ∃ b, (s ∩ f ⁻¹' {b}).Infinite := by
  by_contra! h
  exact hs ((Set.finite_iUnion h).subset fun a ha => Set.mem_iUnion.2 ⟨f a, ha, rfl⟩)

end Paclib
