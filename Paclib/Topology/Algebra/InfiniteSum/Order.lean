/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.
-/
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Topology.Algebra.InfiniteSum.Order`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `Multipliable.prod_le_tprod_set`) -/
@[to_additive Paclib.Summable.sum_le_tsum_set /-- (formal-conjectures: `Summable.sum_le_tsum_set`) -/]
theorem Multipliable.prod_le_tprod_set {ι α : Type*} [PartialOrder α] [CommGroup α] [IsOrderedMonoid α] [UniformSpace α]
    [IsUniformGroup α] [CompleteSpace α] [OrderClosedTopology α] {f : ι → α} {s : Finset ι} {t : Set ι} (hf : Multipliable f)
    (hst : ↑s ⊆ t) (hft : ∀ i ∈ t, i ∉ s → 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏' i : t, f i := by
  have h_prod_eq : ∏ i ∈ s, f i = ∏ i ∈ s, t.mulIndicator f i :=
    Finset.prod_congr rfl fun i hi => (Set.mulIndicator_of_mem (hst hi) f).symm
  show ∏ i ∈ s, f i ≤ ∏' i : t, f i
  rw [tprod_subtype, h_prod_eq]
  exact (hf.mulIndicator t).prod_le_tprod s fun i hi => Set.one_le_mulIndicator_apply fun hit => hft i hit hi

end Paclib
