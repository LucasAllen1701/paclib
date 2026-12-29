/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/Stacks (commit d759079), Apache 2.0.
-/
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Paclib.RingTheory.Jacobson.Ideal
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.RingTheory.Localization.Ideal`

## From Stacks

The lemmas marked "Stacks" are adapted from the `StacksCore` part of AxiomMath's formalization of the Stacks project, which is under the
Apache 2.0 licence, as paclib is. `docs/stacks.md` says how they were chosen.
-/

namespace Paclib

/-- If adding an element of `I` to one of `S` stays in `S`, then `I` lands in the Jacobson radical of the localization at `S`.
(Stacks: `Ideal.map_le_ringJacobson_of_add_mem`) -/
theorem Ideal.map_algebraMap_le_jacobson {A : Type*} [CommSemiring A] {S : Submonoid A} {I : Ideal A} (B : Type*) [CommRing B]
    [Algebra A B] [IsLocalization S B] (h : ∀ s ∈ S, ∀ i ∈ I, s + i ∈ S) : I.map (algebraMap A B) ≤ Ring.jacobson B := by
  have h_isUnit_algebraMap (t : S) (i : I) : IsUnit (algebraMap A B (t + i)) :=
    IsLocalization.map_units B (⟨t + i, h t t.2 i i.2⟩ : S)
  have h_eq (z : B) (i : I) (t : S) (hz : z * algebraMap A B t = algebraMap A B i) :
      (1 + z) * algebraMap A B t = algebraMap A B (t + i) := by
    rw [add_mul, one_mul, hz, map_add]
  have h_isUnit (z : B) (hz : z ∈ I.map (algebraMap A B)) : IsUnit (1 + z) := by
    obtain ⟨⟨i, t⟩, hit⟩ := (IsLocalization.mem_map_algebraMap_iff S B).1 hz
    exact isUnit_of_mul_isUnit_left (h_eq z i t hit ▸ h_isUnit_algebraMap t i)
  show I.map (algebraMap A B) ≤ Ring.jacobson B
  exact Ideal.le_ringJacobson_iff_forall_isUnit.2 h_isUnit

/-- Localizing `I • M` gives the extended ideal times the localized module. (Stacks: `Submodule.localized'_smul_top`) -/
theorem Submodule.localized'_smul_top {A X Y : Type*} (B : Type*) [CommSemiring A] [CommSemiring B] [Algebra A B] (S : Submonoid A)
    [IsLocalization S B] (I : Ideal A) [AddCommMonoid X] [AddCommMonoid Y] [Module A X] [Module A Y] [Module B Y] [IsScalarTower A B Y]
    (f : X →ₗ[A] Y) [IsLocalizedModule S f] :
    (I • (⊤ : Submodule A X)).localized' B S f = I.map (algebraMap A B) • ⊤ := by
  rw [Submodule.localized'_smul, Ideal.localized'_eq_map, Submodule.localized'_top]

end Paclib
