/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/Stacks (commit d759079), Apache 2.0.
-/
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.RingTheory.Ideal.Quotient.Basic`

## From Stacks

The lemmas marked "Stacks" are adapted from the `StacksCore` part of AxiomMath's formalization of the Stacks project, which is under the
Apache 2.0 licence, as paclib is. `docs/stacks.md` says how they were chosen.
-/

namespace Paclib

/-- The preimage of the image of a submonoid `S` in `R ⧸ I` is `S + I`. (Stacks: `Submonoid.mem_addIdeal`, where `S + I` is a definition) -/
theorem Ideal.mem_comap_mk_map_mk_iff {R : Type*} [Ring R] {S : Submonoid R} {I : Ideal R} [I.IsTwoSided] {x : R} :
    x ∈ (S.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) ↔ ∃ s ∈ S, x - s ∈ I := by
  simp only [Submonoid.mem_comap, Submonoid.mem_map, eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem]

end Paclib
