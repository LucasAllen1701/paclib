/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/Stacks (commit d759079), Apache 2.0.
-/
import Mathlib.RingTheory.Nakayama
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Paclib.Algebra.Module.LocalizedModule.Submodule
import Paclib.LinearAlgebra.Quotient.Basic
import Paclib.RingTheory.Finiteness.Basic
import Paclib.RingTheory.Ideal.Quotient.Basic
import Paclib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-!
# Nakayama's lemma at the place of `Mathlib.RingTheory.Nakayama`

## From Stacks

The lemmas marked "Stacks" are adapted from the `StacksCore` part of AxiomMath's formalization of the Stacks project, which is under the
Apache 2.0 licence, as paclib is. `docs/stacks.md` says how they were chosen.
-/

namespace Paclib

/-! ### A nilpotent ideal

With a nilpotent ideal, Nakayama's lemma needs no finite module. -/

/-- Nakayama's lemma for a nilpotent ideal: if `K ≤ I • K`, then `K = 0`.
(Stacks: `Submodule.eq_bot_of_le_smul_of_isNilpotent`, tag 00DV (9)) -/
theorem Submodule.eq_bot_of_le_smul_of_isNilpotent {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {I : Ideal R}
    {K : Submodule R M} (hI : IsNilpotent I) (h : K ≤ I • K) : K = ⊥ := by
  obtain ⟨n, hn⟩ := hI
  simpa [hn] using le_pow_smul h n

/-- If `L ≤ K ⊔ I • L` with `I` nilpotent, then `L ≤ K`. (Stacks: `Submodule.le_of_le_smul_of_isNilpotent`, tag 00DV (10)) -/
theorem Submodule.le_of_le_sup_smul_of_isNilpotent {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {I : Ideal R}
    {K L : Submodule R M} (hI : IsNilpotent I) (h : L ≤ K ⊔ I • L) : L ≤ K := by
  have h_map_le : L.map K.mkQ ≤ I • L.map K.mkQ := by
    simpa [Submodule.map_sup, Submodule.map_smul''] using Submodule.map_mono (f := K.mkQ) h
  show L ≤ K
  rw [← Submodule.ker_mkQ K, LinearMap.le_ker_iff_map]
  exact Submodule.eq_bot_of_le_smul_of_isNilpotent hI h_map_le

/-- If `N → M ⧸ I • M` is surjective and `I` is nilpotent, then `N → M` is surjective.
(Stacks: `LinearMap.surjective_of_surjective_comp_mkQ_of_isNilpotent`, tag 00DV (11)) -/
theorem LinearMap.surjective_of_surjective_mkQ_comp_of_isNilpotent {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {I : Ideal R} (hI : IsNilpotent I) {f : N →ₗ[R] M}
    (h : Function.Surjective ((I • (⊤ : Submodule R M)).mkQ ∘ₗ f)) : Function.Surjective f := by
  have h_sup : LinearMap.range f ⊔ I • ⊤ = ⊤ := sup_comm (I • ⊤) (LinearMap.range f) ▸ Submodule.mkQ_comp_surjective_iff.1 h
  show Function.Surjective f
  exact LinearMap.range_eq_top.1 (top_le_iff.1 (Submodule.le_of_le_sup_smul_of_isNilpotent hI h_sup.ge))

/-- If `s` spans `M ⧸ I • M` and `I` is nilpotent, then `s` spans `M`.
(Stacks: `Submodule.span_eq_top_of_span_image_mkQ_eq_top_of_isNilpotent`, tag 00DV (12)) -/
theorem Submodule.span_eq_top_of_isNilpotent {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {I : Ideal R} (hI : IsNilpotent I) {s : Set M} (h : Submodule.span R ((I • (⊤ : Submodule R M)).mkQ '' s) = ⊤) :
    Submodule.span R s = ⊤ := by
  have h_sup : Submodule.span R s ⊔ I • ⊤ = ⊤ := sup_comm (I • ⊤) (Submodule.span R s) ▸ Submodule.span_image_mkQ_eq_top_iff.1 h
  show Submodule.span R s = ⊤
  exact top_le_iff.1 (Submodule.le_of_le_sup_smul_of_isNilpotent hI h_sup.ge)

/-! ### A finite module

Without a condition on `I`, Nakayama's lemma holds after one element is inverted. -/

section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] {I : Ideal R} {K : Submodule R M}

/-- Nakayama's lemma at a submonoid `S` with `S + I ⊆ S`: if every element of a finite module `M` is moved into `I • M + K` by some element of
`S`, then one element of `S` moves all of `M` into `K`.
(Stacks: `Submodule.span_image_eq_top_of_span_image_toLocalizedQuotient'_eq_top`, in the language of localizations) -/
theorem Submodule.exists_mem_forall_smul_mem_of_forall_add_mem {S : Submonoid R} (hS : ∀ s ∈ S, ∀ i ∈ I, s + i ∈ S)
    (h : ∀ m : M, ∃ t ∈ S, t • m ∈ I • ⊤ ⊔ K) : ∃ t ∈ S, ∀ m : M, t • m ∈ K := by
  have h_mkQ_mem (t : R) (m : M) (ht : t • m ∈ I • ⊤ ⊔ K) : t • K.mkQ m ∈ (I • ⊤ : Submodule R (M ⧸ K)) := by
    simpa [Submodule.map_sup, Submodule.map_smul'', Submodule.range_mkQ] using Submodule.mem_map_of_mem (f := K.mkQ) ht
  have h_range_le (t : R) (ht : ∀ m : M, t • m ∈ I • ⊤ ⊔ K) :
      LinearMap.range (algebraMap R (Module.End R (M ⧸ K)) t) ≤ I • ⊤ :=
    LinearMap.range_le_iff_comap.2 (eq_top_iff.2 fun q _ => K.mkQ_surjective.forall.2 (fun m => h_mkQ_mem t m (ht m)) q)
  have h_eval_smul_mem (t : R) (p : Polynomial R) (hp : Polynomial.aeval (algebraMap R (Module.End R (M ⧸ K)) t) p = 0) (m : M) :
      p.eval t • m ∈ K := by
    simpa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] using
      LinearMap.congr_fun ((Polynomial.aeval_algebraMap_apply _ t p).symm.trans hp) (K.mkQ m)
  have h_of_forall (t : R) (htS : t ∈ S) (ht : ∀ m : M, t • m ∈ I • ⊤ ⊔ K) : ∃ t ∈ S, ∀ m : M, t • m ∈ K := by
    obtain ⟨p, hp, -, hpI, hp0⟩ :=
      LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero (R := R) _ I (h_range_le t ht)
    exact ⟨p.eval t, Polynomial.Monic.eval_mem hp hS (fun k hk => Ideal.pow_le_self (by omega) (hpI k)) htS,
      h_eval_smul_mem t p hp0⟩
  show ∃ t ∈ S, ∀ m : M, t • m ∈ K
  obtain ⟨t, htS, ht⟩ := Submodule.exists_mem_forall_smul_mem h
  exact h_of_forall t htS ht

/-- Nakayama's lemma for any submonoid `S`: the one element that moves all of `M` into `K` is in `S + I`. -/
theorem Submodule.exists_sub_mem_and_forall_smul_mem {S : Submonoid R} (h : ∀ m : M, ∃ t ∈ S, t • m ∈ I • ⊤ ⊔ K) :
    ∃ r : R, (∃ s ∈ S, r - s ∈ I) ∧ ∀ m : M, r • m ∈ K := by
  have h_add_mem (s : R) (hs : s ∈ (S.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I)) (i : R) (hi : i ∈ I) :
      s + i ∈ (S.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) := by
    simpa [Ideal.Quotient.eq_zero_iff_mem.2 hi] using hs
  have h_exists (m : M) : ∃ t ∈ (S.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I), t • m ∈ I • ⊤ ⊔ K :=
    (h m).imp fun _ ht => ⟨Submonoid.le_comap_map S ht.1, ht.2⟩
  show ∃ r : R, (∃ s ∈ S, r - s ∈ I) ∧ ∀ m : M, r • m ∈ K
  obtain ⟨r, hr, hrK⟩ := Submodule.exists_mem_forall_smul_mem_of_forall_add_mem h_add_mem h_exists
  exact ⟨r, Ideal.mem_comap_mk_map_mk_iff.1 hr, hrK⟩

/-- If `N → M ⧸ I • M` is surjective, then for some `r` in `1 + I`, `N → M` is surjective after localizing at the powers of `r`.
(Stacks: `LinearMap.exists_sub_one_mem_and_map_surjective_of_surjective_comp_mkQ`, tag 00DV (5)) -/
theorem LinearMap.exists_sub_one_mem_and_map_surjective {N : Type*} [AddCommGroup N] [Module R N] {f : N →ₗ[R] M}
    (h : Function.Surjective ((I • (⊤ : Submodule R M)).mkQ ∘ₗ f)) :
    ∃ r : R, r - 1 ∈ I ∧ ∀ {N' M' : Type*} [AddCommMonoid N'] [Module R N'] [AddCommMonoid M'] [Module R M'] (g : N →ₗ[R] N')
      (g' : M →ₗ[R] M') [IsLocalizedModule (Submonoid.powers r) g] [IsLocalizedModule (Submonoid.powers r) g'],
      Function.Surjective (IsLocalizedModule.map (Submonoid.powers r) g g' f) := by
  obtain ⟨r, hr, hrf⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup Module.Finite.fg_top le_rfl
    ((sup_comm _ _).trans (Submodule.mkQ_comp_surjective_iff.1 h)).ge
  exact ⟨r, hr, fun g g' _ _ => LinearMap.map_powers_surjective g g' fun m =>
    hrf (Submodule.smul_mem_pointwise_smul m r ⊤ trivial)⟩

/-- If `s` spans `M ⧸ I • M`, then for some `r` in `1 + I`, `s` spans `M` after localizing at the powers of `r`.
(Stacks: `Submodule.exists_sub_one_mem_and_span_image_eq_top`, tag 00DV (7)) -/
theorem Submodule.exists_sub_one_mem_and_span_image_eq_top {s : Set M}
    (h : Submodule.span R ((I • (⊤ : Submodule R M)).mkQ '' s) = ⊤) :
    ∃ r : R, r - 1 ∈ I ∧ ∀ {A M' : Type*} [CommSemiring A] [Algebra R A] [AddCommMonoid M'] [Module R M'] [Module A M']
      [IsScalarTower R A M'] [IsLocalization (Submonoid.powers r) A] (g : M →ₗ[R] M') [IsLocalizedModule (Submonoid.powers r) g],
      Submodule.span A (g '' s) = ⊤ := by
  obtain ⟨r, hr, hrs⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup Module.Finite.fg_top le_rfl
    ((sup_comm _ _).trans (Submodule.span_image_mkQ_eq_top_iff.1 h)).ge
  exact ⟨r, hr, fun {A _} _ _ _ _ _ _ _ g _ => Submodule.span_image_powers_eq_top A g fun m =>
    hrs (Submodule.smul_mem_pointwise_smul m r ⊤ trivial)⟩

/-- If `s` spans the localization of `M ⧸ I • M` at `S`, then for some `r` in `S + I`, `s` spans `M` after localizing at the powers of `r`.
(Stacks: `Submodule.exists_mem_addIdeal_and_span_image_eq_top`, tag 0GLX) -/
theorem Submodule.exists_sub_mem_and_span_image_eq_top {s : Set M} (S : Submonoid R) {B Q : Type*} [CommSemiring B] [Algebra R B]
    [IsLocalization S B] [AddCommMonoid Q] [Module R Q] [Module B Q] [IsScalarTower R B Q]
    (f : (M ⧸ I • (⊤ : Submodule R M)) →ₗ[R] Q) [IsLocalizedModule S f]
    (h : Submodule.span B (f '' ((I • (⊤ : Submodule R M)).mkQ '' s)) = ⊤) :
    ∃ r : R, (∃ t ∈ S, r - t ∈ I) ∧ ∀ {A M' : Type*} [CommSemiring A] [Algebra R A] [AddCommMonoid M'] [Module R M'] [Module A M']
      [IsScalarTower R A M'] [IsLocalization (Submonoid.powers r) A] (g : M →ₗ[R] M') [IsLocalizedModule (Submonoid.powers r) g],
      Submodule.span A (g '' s) = ⊤ := by
  obtain ⟨r, hr, hrs⟩ := Submodule.exists_sub_mem_and_forall_smul_mem (K := Submodule.span R s) fun m =>
    ((Submodule.span_image_eq_top_iff B S f).1 h (Submodule.mkQ _ m)).imp fun t ht =>
      ⟨ht.1, Submodule.mkQ_mem_span_image_iff.1 (map_smul (Submodule.mkQ _) t m ▸ ht.2)⟩
  exact ⟨r, hr, fun {A _} _ _ _ _ _ _ _ g _ => Submodule.span_image_powers_eq_top A g hrs⟩

end

end Paclib
