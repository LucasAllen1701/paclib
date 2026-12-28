/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Topology.IsLocalHomeomorph`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.IsLocallyInjective _root_.Filter _root_.Set _root_.Topology in
/-- A continuous, open, locally injective map is a local homeomorphism. (abc-lean:
`IsLocallyInjective.isLocalHomeomorph`) -/
theorem IsLocallyInjective.isLocalHomeomorph {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] {p : X → E} (inj : IsLocallyInjective p) (continuous : Continuous p)
    (isOpenMap : IsOpenMap p) :
    IsLocalHomeomorph p := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x => ?_
  obtain ⟨N, isOpen, mem, injOn⟩ := inj x
  exact ⟨N, isOpen.mem_nhds mem, .of_continuous_injective_isOpenMap
    (continuous.comp continuous_subtype_val) injOn.injective
    (isOpenMap.comp isOpen.isOpenMap_subtype_val)⟩

open _root_.Set in
/-- A compact fibre of a local homeomorphism is finite, since it is discrete. (abc-lean:
`IsLocalHomeomorph.finite_fiber`) -/
theorem IsLocalHomeomorph.finite_fiber {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {p : X → E} (hp : IsLocalHomeomorph p) {y : E} (compact : IsCompact (p ⁻¹' {y})) :
    (p ⁻¹' {y}).Finite :=
  compact.finite <| hp.isLocalHomeomorphOn.isDiscrete_of_image
    (subsingleton_singleton.anti (image_preimage_subset ..)).isDiscrete

end Paclib
