/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/Stacks (commit d759079), Apache 2.0.
-/
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Module.LocalizedModule.Basic`

## From Stacks

The lemmas marked "Stacks" are adapted from the `StacksCore` part of AxiomMath's formalization of the Stacks project, which is under the
Apache 2.0 licence, as paclib is. `docs/stacks.md` says how they were chosen.
-/

namespace Paclib

/-- A scalar that acts invertibly on a module acts invertibly on its localizations.
(Stacks: `LocalizedModule.isUnit_algebraMap_end_of_isUnit`, for `LocalizedModule S M`) -/
theorem IsLocalizedModule.isUnit_algebraMap_end {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M]
    [Module R N] (S : Submonoid R) (f : M →ₗ[R] N) [IsLocalizedModule S f] {r : R} (hr : IsUnit (algebraMap R (Module.End R M) r)) :
    IsUnit (algebraMap R (Module.End R N) r) := by
  have h_map : IsLocalizedModule.map S f f (algebraMap R (Module.End R M) r) = algebraMap R (Module.End R N) r :=
    IsLocalizedModule.linearMap_ext S f f (by ext; simp)
  have h_bijective : Function.Bijective (algebraMap R (Module.End R M) r) := (Module.End.isUnit_iff _).1 hr
  show IsUnit (algebraMap R (Module.End R N) r)
  rw [Module.End.isUnit_iff, ← h_map]
  exact ⟨IsLocalizedModule.map_injective S f f _ h_bijective.1, IsLocalizedModule.map_surjective S f f _ h_bijective.2⟩

end Paclib
