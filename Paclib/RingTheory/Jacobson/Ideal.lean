/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/Stacks (commit d759079), Apache 2.0.
-/
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.RingTheory.Jacobson.Ideal`

## From Stacks

The lemmas marked "Stacks" are adapted from the `StacksCore` part of AxiomMath's formalization of the Stacks project, which is under the
Apache 2.0 licence, as paclib is. `docs/stacks.md` says how they were chosen.
-/

namespace Paclib

/-- An ideal `I` lies in the Jacobson radical if and only if `1 + x` is a unit for every `x` in `I`.
(Stacks: `Ideal.le_ringJacobson_iff_isUnit_one_add`, tag 0AME) -/
theorem Ideal.le_ringJacobson_iff_forall_isUnit {R : Type*} [CommRing R] {I : Ideal R} :
    I ≤ Ring.jacobson R ↔ ∀ x ∈ I, IsUnit (1 + x) := by
  have h_isUnit (h : I ≤ Ring.jacobson R) (x : R) (hx : x ∈ I) : IsUnit (1 + x) := by
    simpa [add_comm] using Ring.mem_jacobson_iff.1 (h hx) 1
  have h_mem (h : ∀ x ∈ I, IsUnit (1 + x)) (x : R) (hx : x ∈ I) : x ∈ Ring.jacobson R :=
    Ring.mem_jacobson_iff.2 fun y => add_comm 1 (x * y) ▸ h _ (I.mul_mem_right y hx)
  show I ≤ Ring.jacobson R ↔ ∀ x ∈ I, IsUnit (1 + x)
  exact ⟨h_isUnit, h_mem⟩

/-- The quotient map by `I` reflects units if and only if `I` lies in the Jacobson radical.
(Stacks: `Ideal.isUnit_of_isUnit_quotient_mk`, tag 0AME, has one direction) -/
theorem Ideal.isLocalHom_mk_iff {R : Type*} [CommRing R] {I : Ideal R} :
    IsLocalHom (Ideal.Quotient.mk I) ↔ I ≤ Ring.jacobson R := by
  have h_map_eq_one (x : R) (hx : x ∈ I) : Ideal.Quotient.mk I (1 + x) = 1 := by
    simp [Ideal.Quotient.eq_zero_iff_mem.2 hx]
  have h_isUnit (_ : IsLocalHom (Ideal.Quotient.mk I)) (x : R) (hx : x ∈ I) : IsUnit (1 + x) :=
    isUnit_of_map_unit (Ideal.Quotient.mk I) (1 + x) (h_map_eq_one x hx ▸ isUnit_one)
  show IsLocalHom (Ideal.Quotient.mk I) ↔ I ≤ Ring.jacobson R
  exact ⟨fun h => Ideal.le_ringJacobson_iff_forall_isUnit.2 (h_isUnit h), isLocalHom_of_le_jacobson⟩

end Paclib
