/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/Stacks (commit d759079), Apache 2.0.
-/
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Module.LocalizedModule.Submodule`

## From Stacks

The lemmas marked "Stacks" are adapted from the `StacksCore` part of AxiomMath's formalization of the Stacks project, which is under the
Apache 2.0 licence, as paclib is. `docs/stacks.md` says how they were chosen.
-/

namespace Paclib

section

variable {R : Type*} (S : Type*) {M N : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M] [AddCommMonoid N] [Module R M]
  [Module R N] [Algebra R S] [Module S N] [IsScalarTower R S N] (p : Submonoid R) [IsLocalization p S] (f : M →ₗ[R] N)
  [IsLocalizedModule p f]

omit [IsLocalization p S] in
/-- A submodule `K` localizes to everything exactly when every element of `M` is moved into `K` by some element of `p`.
(Stacks: `Submodule.localized₀_eq_top_iff`) -/
theorem Submodule.localized₀_eq_top_iff {K : Submodule R M} : K.localized₀ p f = ⊤ ↔ ∀ m : M, ∃ t ∈ p, t • m ∈ K := by
  have h_eq (m n : M) (u : p) (hu : IsLocalizedModule.mk' f n u = f m) : f ((u : R) • m) = f n := by
    rw [map_smul, ← hu]
    exact IsLocalizedModule.mk'_cancel' f n u
  have h_of_eq (m n : M) (hn : n ∈ K) (u : p) (h : f ((u : R) • m) = f n) : ∃ t ∈ p, t • m ∈ K := by
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := p) h
    exact ⟨c * u, p.mul_mem c.2 u.2, mul_smul (c : R) (u : R) m ▸ hc ▸ K.smul_mem c hn⟩
  have h_exists (h : K.localized₀ p f = ⊤) (m : M) : ∃ t ∈ p, t • m ∈ K := by
    obtain ⟨n, hn, u, hu⟩ := h.ge (Submodule.mem_top (x := f m))
    exact h_of_eq m n hn u (h_eq m n u hu)
  have h_mem (h : ∀ m : M, ∃ t ∈ p, t • m ∈ K) (m : M) (u : p) : IsLocalizedModule.mk' f m u ∈ K.localized₀ p f := by
    obtain ⟨t, htp, ht⟩ := h m
    exact ⟨t • m, ht, ⟨t, htp⟩ * u, IsLocalizedModule.mk'_cancel_left f m ⟨t, htp⟩ u⟩
  have h_top_le (h : ∀ m : M, ∃ t ∈ p, t • m ∈ K) : ⊤ ≤ K.localized₀ p f := by
    rintro x -
    obtain ⟨⟨m, u⟩, rfl⟩ := IsLocalizedModule.mk'_surjective p f x
    exact h_mem h m u
  show K.localized₀ p f = ⊤ ↔ ∀ m : M, ∃ t ∈ p, t • m ∈ K
  exact ⟨h_exists, fun h => top_le_iff.1 (h_top_le h)⟩

/-- `Paclib.Submodule.localized₀_eq_top_iff` for the localization as a module over the localized ring.
(Stacks: `Submodule.localized'_eq_top_iff`) -/
theorem Submodule.localized'_eq_top_iff {K : Submodule R M} : K.localized' S p f = ⊤ ↔ ∀ m : M, ∃ t ∈ p, t • m ∈ K := by
  rw [← Submodule.restrictScalars_eq_top_iff (S := R), Submodule.restrictScalars_localized', Submodule.localized₀_eq_top_iff]

/-- A set spans the localization exactly when every element of `M` is moved into its span by some element of `p`.
(Stacks: `Submodule.span_image_eq_top_iff`) -/
theorem Submodule.span_image_eq_top_iff {s : Set M} :
    Submodule.span S (f '' s) = ⊤ ↔ ∀ m : M, ∃ t ∈ p, t • m ∈ Submodule.span R s := by
  rw [← Submodule.localized'_span S p f s, Submodule.localized'_eq_top_iff]

variable {P : Type*} [AddCommMonoid P] [Module R P] (T : Type*) [CommSemiring T] [Algebra R T] [Module T P] [IsScalarTower R T P]
  {q : Submonoid R} [IsLocalization q T] (g : M →ₗ[R] P) [IsLocalizedModule q g]

/-- A submodule that localizes to everything at `p` does so at every larger `q`. (Stacks: `Submodule.localized'_eq_top_of_le`) -/
theorem Submodule.localized'_eq_top_of_le (hpq : p ≤ q) {K : Submodule R M} (h : K.localized' S p f = ⊤) :
    K.localized' T q g = ⊤ := by
  have h_exists (m : M) : ∃ t ∈ p, t • m ∈ K := (Submodule.localized'_eq_top_iff S p f).1 h m
  show K.localized' T q g = ⊤
  exact (Submodule.localized'_eq_top_iff T q g).2 fun m => (h_exists m).imp fun _ ht => ⟨hpq ht.1, ht.2⟩

/-- A set that spans the localization at `p` spans the one at every larger `q`. (Stacks: `Submodule.span_image_eq_top_of_le`) -/
theorem Submodule.span_image_eq_top_of_le (hpq : p ≤ q) {s : Set M} (h : Submodule.span S (f '' s) = ⊤) :
    Submodule.span T (g '' s) = ⊤ := by
  rw [← Submodule.localized'_span T q g]
  exact Submodule.localized'_eq_top_of_le S p f T g hpq (Submodule.localized'_span S p f s ▸ h)

end

/-- A localization of `M ⧸ K` is zero exactly when every element of `M` is moved into `K` by some element of `S`.
(Stacks: `Submodule.subsingleton_iff_forall_exists_smul_mem`) -/
theorem Submodule.subsingleton_iff_forall_exists_smul_mem {R M Q : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommMonoid Q] [Module R Q] (S : Submonoid R) {K : Submodule R M} (g : (M ⧸ K) →ₗ[R] Q) [IsLocalizedModule S g] :
    Subsingleton Q ↔ ∀ m : M, ∃ t ∈ S, t • m ∈ K := by
  rw [IsLocalizedModule.subsingleton_iff S g, (Submodule.Quotient.mk_surjective K).forall]
  simp [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]

/-! ### The powers of one element -/

/-- If `r` moves all of `M` into the range of `N → M`, then `N → M` is surjective after localizing at the powers of `r`. -/
theorem LinearMap.map_powers_surjective {R M N M' N' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N'] {r : R} (g : N →ₗ[R] N') (g' : M →ₗ[R] M')
    [IsLocalizedModule (Submonoid.powers r) g] [IsLocalizedModule (Submonoid.powers r) g'] {f : N →ₗ[R] M}
    (h : ∀ m : M, r • m ∈ LinearMap.range f) : Function.Surjective (IsLocalizedModule.map (Submonoid.powers r) g g' f) := by
  rw [← LinearMap.range_eq_top, LinearMap.range_localizedMap_eq_localized₀_range, Submodule.localized₀_eq_top_iff]
  exact fun m => ⟨r, Submonoid.mem_powers r, h m⟩

/-- If `r` moves all of `M` into the span of `s`, then `s` spans `M` after localizing at the powers of `r`. -/
theorem Submodule.span_image_powers_eq_top {R M M' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
    {r : R} (A : Type*) [CommSemiring A] [Algebra R A] [IsLocalization (Submonoid.powers r) A] [Module A M'] [IsScalarTower R A M']
    (g : M →ₗ[R] M') [IsLocalizedModule (Submonoid.powers r) g] {s : Set M} (h : ∀ m : M, r • m ∈ Submodule.span R s) :
    Submodule.span A (g '' s) = ⊤ :=
  (Submodule.span_image_eq_top_iff A (Submonoid.powers r) g).2 fun m => ⟨r, Submonoid.mem_powers r, h m⟩

end Paclib
