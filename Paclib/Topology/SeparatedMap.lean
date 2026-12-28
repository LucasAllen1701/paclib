/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Topology.SeparatedMap
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Topology.SeparatedMap`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.IsSeparatedMap _root_.Filter _root_.Set _root_.Topology in
/-- The source of a continuous separated map to a Hausdorff space is Hausdorff. (abc-lean:
`IsSeparatedMap.t2Space`) -/
theorem IsSeparatedMap.t2Space {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : X → E}
    [T2Space E] (sep : IsSeparatedMap p) (hp : Continuous p) :
    T2Space X := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases same_fiber : p x = p y
  · exact sep x y same_fiber hxy
  · exact separated_by_continuous hp same_fiber

end Paclib
