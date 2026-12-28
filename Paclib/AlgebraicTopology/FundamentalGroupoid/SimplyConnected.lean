/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.IsSimplyConnected _root_.CategoryTheory _root_.Filter _root_.Set _root_.Topology _root_.unitInterval _root_.Path.Homotopic in
/-- Two paths in a simply connected set with the same ends are homotopic. (abc-lean:
`IsSimplyConnected.homotopic`) -/
theorem IsSimplyConnected.homotopic {Y : Type*} [TopologicalSpace Y] {U : Set Y} {x y : Y}
    (hU : IsSimplyConnected U) {γ δ : Path x y} (hγ : range γ ⊆ U) (hδ : range δ ⊆ U) :
    γ.Homotopic δ := by
  have h_simplyConnectedSpace := hU.simplyConnectedSpace
  let inside {η : Path x y} (hη : range η ⊆ U) :
      Path (⟨x, hγ γ.source_mem_range⟩ : U) ⟨y, hγ γ.target_mem_range⟩ :=
    { toFun t := ⟨η t, hη (mem_range_self t)⟩, source' := by simp, target' := by simp }
  show γ.Homotopic δ
  exact (SimplyConnectedSpace.paths_homotopic (inside hγ) (inside hδ)).map
    ⟨_, continuous_subtype_val⟩

end Paclib
