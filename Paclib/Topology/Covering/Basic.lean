/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Topology.Covering.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Topology.Covering.Basic`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.IsCoveringMapOn _root_.Filter _root_.Set _root_.Topology in
/-- A map that is a covering over a set containing its image is a local homeomorphism. (abc-lean:
`IsCoveringMapOn.isLocalHomeomorph`) -/
theorem IsCoveringMapOn.isLocalHomeomorph {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {p : X → E} {s : Set E} (hp : IsCoveringMapOn p s) (mem : ∀ x, p x ∈ s) :
    IsLocalHomeomorph p :=
  isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 (hp.isLocalHomeomorphOn.mono fun x _ => mem x)

end Paclib
