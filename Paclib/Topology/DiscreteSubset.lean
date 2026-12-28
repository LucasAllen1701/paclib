/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Topology.DiscreteSubset`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Filter _root_.Set _root_.Topology in
/-- If `s ∩ t` is discrete, then `s \ t` is a punctured neighbourhood within `s` of each point of `s ∩ t`.
(Tau Ceti: `IsDiscrete.sdiff_mem_nhdsWithin`) -/
theorem IsDiscrete.sdiff_mem_nhdsWithin_sdiff {X : Type*} [TopologicalSpace X] {s t : Set X} (h : IsDiscrete (s ∩ t)) {x : X} (hs : x ∈ s) (ht : x ∈ t) :
    s \ t ∈ 𝓝[s \ {x}] x := by
  have h_compl_mem : (s ∩ t)ᶜ ∈ 𝓝[≠] x := disjoint_principal_right.1 (disjoint_iff.2 (isDiscrete_iff_nhdsNE.1 h x ⟨hs, ht⟩))
  show s \ t ∈ 𝓝[s \ {x}] x
  rw [Set.sdiff_eq, Set.inter_comm, nhdsWithin_inter']
  exact mem_of_superset (inter_mem_inf h_compl_mem (mem_principal_self s)) fun y hy => ⟨hy.2, fun hyt => hy.1 ⟨hy.2, hyt⟩⟩

end Paclib
