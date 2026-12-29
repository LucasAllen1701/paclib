/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/Stacks (commit d759079), Apache 2.0.
-/
import Mathlib.RingTheory.Support
import Paclib.Algebra.Module.LocalizedModule.Submodule
import Paclib.RingTheory.Finiteness.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.RingTheory.Support`

## From Stacks

The lemmas marked "Stacks" are adapted from the `StacksCore` part of AxiomMath's formalization of the Stacks project, which is under the
Apache 2.0 licence, as paclib is. `docs/stacks.md` says how they were chosen.
-/

namespace Paclib

/-- If a localization of a finite module at `S` is zero, then so is the localization at the powers of one element of `S`. Mathlib has this for
the complement of a prime ideal. (Stacks: `LocalizedModule.exists_mem_subsingleton_away`) -/
theorem IsLocalizedModule.exists_mem_subsingleton_away {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] [Module.Finite R M] (S : Submonoid R) (f : M →ₗ[R] N) [IsLocalizedModule S f] [Subsingleton N] :
    ∃ r ∈ S, Subsingleton (LocalizedModule.Away r M) := by
  have h_exists (m : M) : ∃ t ∈ S, t • m ∈ (⊥ : Submodule R M) := (IsLocalizedModule.subsingleton_iff S f).1 ‹_› m
  have h_subsingleton (t : R) (ht : ∀ m : M, t • m ∈ (⊥ : Submodule R M)) : Subsingleton (LocalizedModule.Away t M) :=
    (IsLocalizedModule.subsingleton_iff (Submonoid.powers t) (LocalizedModule.mkLinearMap _ M)).2 fun m =>
      ⟨t, Submonoid.mem_powers t, ht m⟩
  show ∃ r ∈ S, Subsingleton (LocalizedModule.Away r M)
  obtain ⟨t, htS, ht⟩ := Submodule.exists_mem_forall_smul_mem h_exists
  exact ⟨t, htS, h_subsingleton t ht⟩

/-- If `N → M` is surjective after localizing at `S` and `M` is finite, then it is so after localizing at the powers of one element of `S`.
Mathlib has this for the complement of a prime ideal.
(Stacks: `Module.exists_localizedMap_away_surjective_of_localizedMap_surjective`, tag 0GLX with `I = 0`) -/
theorem LinearMap.exists_mem_map_powers_surjective {R M N M' N' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N'] [Module.Finite R M]
    (S : Submonoid R) (g : N →ₗ[R] N') (g' : M →ₗ[R] M') [IsLocalizedModule S g] [IsLocalizedModule S g'] {f : N →ₗ[R] M}
    (h : Function.Surjective (IsLocalizedModule.map S g g' f)) :
    ∃ r ∈ S, Function.Surjective (LocalizedModule.map (Submonoid.powers r) f) := by
  have h_exists : ∀ m : M, ∃ t ∈ S, t • m ∈ LinearMap.range f := by
    rwa [← Submodule.localized₀_eq_top_iff S g', ← LinearMap.range_localizedMap_eq_localized₀_range S g, LinearMap.range_eq_top]
  show ∃ r ∈ S, Function.Surjective (LocalizedModule.map (Submonoid.powers r) f)
  obtain ⟨r, hrS, hr⟩ := Submodule.exists_mem_forall_smul_mem h_exists
  exact ⟨r, hrS, LinearMap.map_powers_surjective (LocalizedModule.mkLinearMap _ N) (LocalizedModule.mkLinearMap _ M) hr⟩

/-- If `s` spans the localization of a finite module at `S`, then it spans the localization at the powers of one element of `S`.
(Stacks: `Submodule.exists_mem_and_span_image_eq_top`, tag 0GLX with `I = 0`) -/
theorem Submodule.exists_mem_and_span_image_eq_top {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] [Module.Finite R M] (S : Submonoid R) {B : Type*} [CommSemiring B] [Algebra R B] [IsLocalization S B] [Module B N]
    [IsScalarTower R B N] (f : M →ₗ[R] N) [IsLocalizedModule S f] {s : Set M} (h : Submodule.span B (f '' s) = ⊤) :
    ∃ r ∈ S, ∀ {A M' : Type*} [CommSemiring A] [Algebra R A] [AddCommMonoid M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
      [IsLocalization (Submonoid.powers r) A] (g : M →ₗ[R] M') [IsLocalizedModule (Submonoid.powers r) g],
      Submodule.span A (g '' s) = ⊤ := by
  obtain ⟨r, hrS, hr⟩ := Submodule.exists_mem_forall_smul_mem ((Submodule.span_image_eq_top_iff B S f).1 h)
  exact ⟨r, hrS, fun {A _} _ _ _ _ _ _ _ g _ => Submodule.span_image_powers_eq_top A g hr⟩

end Paclib
