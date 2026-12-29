/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/Stacks (commit d759079), Apache 2.0.
-/
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Paclib.RingTheory.Ideal.Maximal
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic`

## From Stacks

The lemmas marked "Stacks" are adapted from the `StacksCore` part of AxiomMath's formalization of the Stacks project, which is under the
Apache 2.0 licence, as paclib is. `docs/stacks.md` says how they were chosen.
-/

namespace Paclib

/-- A semiring is local if and only if it has a maximal ideal outside which every element is a unit.
(Stacks: `isLocalRing_iff_exists_maximal_isUnit`, tag 00E9) -/
theorem isLocalRing_iff_exists_isMaximal {R : Type*} [CommSemiring R] :
    IsLocalRing R ↔ ∃ m : Ideal R, m.IsMaximal ∧ ∀ x ∉ m, IsUnit x := by
  have h_exists (_ : IsLocalRing R) : ∃ m : Ideal R, m.IsMaximal ∧ ∀ x ∉ m, IsUnit x :=
    ⟨IsLocalRing.maximalIdeal R, inferInstance, fun _ => IsLocalRing.notMem_maximalIdeal.1⟩
  have h_mem (m : Ideal R) (h : ∀ x ∉ m, IsUnit x) (x : R) (hx : x ∈ nonunits R) : x ∈ m :=
    not_not.1 (mt (h x) hx)
  have h_nonunits (m : Ideal R) (hm : m.IsMaximal) (h : ∀ x ∉ m, IsUnit x) (a b : R) (ha : a ∈ nonunits R) (hb : b ∈ nonunits R) :
      a + b ∈ nonunits R := fun hu =>
    hm.ne_top (m.eq_top_of_isUnit_mem (m.add_mem (h_mem m h a ha) (h_mem m h b hb)) hu)
  have h_isLocalRing (m : Ideal R) (hm : m.IsMaximal) (h : ∀ x ∉ m, IsUnit x) : IsLocalRing R :=
    @IsLocalRing.of_nonunits_add R _ (Ideal.IsMaximal.nontrivial hm) (h_nonunits m hm h)
  show IsLocalRing R ↔ ∃ m : Ideal R, m.IsMaximal ∧ ∀ x ∉ m, IsUnit x
  exact ⟨h_exists, fun ⟨m, hm, h⟩ => h_isLocalRing m hm h⟩

end Paclib
