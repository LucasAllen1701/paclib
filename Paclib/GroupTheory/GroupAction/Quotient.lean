/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Paclib.Data.Set.Finite.Range
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.GroupAction.Quotient`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.MulAction in
/-- A point has a finite orbit if and only if its stabiliser has finite index. (abc-lean:
`MulAction.finite_orbit_iff`) -/
theorem MulAction.finite_orbit_iff {G X : Type*} [Group G] [MulAction G X] {x : X} :
    (orbit G x).Finite ↔ (stabilizer G x).FiniteIndex :=
  (orbitEquivQuotientStabilizer G x).finite_iff.trans Subgroup.finiteIndex_iff_finite_quotient.symm

open _root_.MulAction in
/-- If what fixes `x` fixes `y`, and the orbit of `x` is finite, then so is the orbit of `y`.
(abc-lean: `MulAction.finite_orbit_of_stabilizer_le`) -/
theorem MulAction.finite_orbit_of_stabilizer_le {G X Y : Type*} [Group G] [MulAction G X]
    [MulAction G Y] {x : X} {y : Y} (le : stabilizer G x ≤ stabilizer G y)
    (finite : (orbit G x).Finite) :
    (orbit G y).Finite :=
  have := finite_orbit_iff.1 finite
  finite_orbit_iff.2 (Subgroup.finiteIndex_of_le le)

open _root_.MulAction in
/-- A finite family whose members have finite orbits has a finite orbit. (abc-lean:
`MulAction.finite_orbit_pi`) -/
theorem MulAction.finite_orbit_pi {G X : Type*} [Monoid G] [MulAction G X] {ι : Type*} [Finite ι]
    {x : ι → X} (finite : ∀ i, (orbit G (x i)).Finite) :
    (orbit G x).Finite :=
  Set.Finite.range_of_forall_mem (Set.Finite.pi' finite) fun g i => mem_orbit (x i) g

open _root_.MulAction in
/-- If the stabiliser of a point is open then its orbit map is locally constant, as it factors
through the discrete space of cosets. (abc-lean: `MulAction.isLocallyConstant_smul`) -/
theorem MulAction.isLocallyConstant_smul {G X : Type*} [Group G] [MulAction G X] {x : X}
    [TopologicalSpace G] [ContinuousMul G] (isOpen : IsOpen (stabilizer G x : Set G)) :
    IsLocallyConstant fun g : G => g • x :=
  have := QuotientGroup.discreteTopology isOpen
  (IsLocallyConstant.of_discrete (ofQuotientStabilizer G x)).comp_continuous
    QuotientGroup.continuous_mk

end Paclib
