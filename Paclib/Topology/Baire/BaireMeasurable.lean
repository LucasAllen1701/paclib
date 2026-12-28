/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Topology.Baire.BaireMeasurable`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open Topology Filter in
/-- (Tau Ceti: a step of `MulAction.isMeagre_or_mem_residual_of_orbitRel_invariant` and of `exists_mem_orientedGS_of_not_isMeagre`) -/
theorem isMeagre_sdiff_of_eventuallyEq_residual {X : Type*} [TopologicalSpace X] {s t : Set X} (h : s =ᵇ t) : IsMeagre (t \ s) :=
  mem_of_superset h.mem_iff fun _ hx hxts => hxts.2 (hx.2 hxts.1)

end Paclib
