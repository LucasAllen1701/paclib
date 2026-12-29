/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/Stacks (commit d759079), Apache 2.0.
-/
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.RingTheory.Ideal.Cotangent`

## From Stacks

The lemmas marked "Stacks" are adapted from the `StacksCore` part of AxiomMath's formalization of the Stacks project, which is under the
Apache 2.0 licence, as paclib is. `docs/stacks.md` says how they were chosen.
-/

namespace Paclib

open _root_.IsLocalRing

variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]

/-- Let `A → B` be a local homomorphism such that the maximal ideal of `B` is finitely generated. If it is surjective on cotangent spaces, then
the maximal ideal of `A` generates the one of `B`. (Stacks: `IsLocalRing.map_maximalIdeal_eq_of_surjective_mapCotangent`) -/
theorem IsLocalRing.map_algebraMap_maximalIdeal (hB : (maximalIdeal B).FG)
    (h : Function.Surjective (Ideal.mapCotangent (maximalIdeal A) (maximalIdeal B) (Algebra.ofId A B)
      (maximalIdeal_comap (algebraMap A B)).ge)) :
    (maximalIdeal A).map (algebraMap A B) = maximalIdeal B := by
  have h_mem_sup (y : B) (a : A) (ha : a ∈ maximalIdeal A) (hay : algebraMap A B a - y ∈ maximalIdeal B ^ 2) :
      y ∈ (maximalIdeal A).map (algebraMap A B) ⊔ maximalIdeal B • maximalIdeal B := by
    rw [← sub_sub_cancel (algebraMap A B a) y, Ideal.smul_eq_mul, ← sq]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Ideal.mem_map_of_mem _ ha)) (Submodule.mem_sup_right hay)
  have h_le : maximalIdeal B ≤ (maximalIdeal A).map (algebraMap A B) ⊔ maximalIdeal B • maximalIdeal B := by
    intro y hy
    obtain ⟨z, hz⟩ := h (Ideal.toCotangent _ ⟨y, hy⟩)
    obtain ⟨a, rfl⟩ := (maximalIdeal A).toCotangent_surjective z
    exact h_mem_sup y a a.2 ((maximalIdeal B).toCotangent_eq.1 hz)
  show (maximalIdeal A).map (algebraMap A B) = maximalIdeal B
  exact (map_maximalIdeal_le _).antisymm (Submodule.le_of_le_smul_of_le_jacobson hB (ringJacobson_eq_maximalIdeal B).ge h_le)

/-- Let `A → B` be a local homomorphism such that `B` is a finite module. If it is surjective on residue fields and the maximal ideal of `A`
generates the one of `B`, then it is surjective. (Stacks: a step of `IsLocalRing.surjective_of_surjective_mapCotangent`) -/
theorem IsLocalRing.surjective_of_map_maximalIdeal_eq [Module.Finite A B]
    (hmap : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) (h : Function.Surjective (ResidueField.map (algebraMap A B))) :
    Function.Surjective (algebraMap A B) := by
  have h_sub_mem (a : A) (b : B) (hab : residue B (algebraMap A B a) = residue B b) :
      algebraMap A B a - b ∈ (maximalIdeal A • ⊤ : Submodule A B) := by
    rw [Ideal.smul_top_eq_map, hmap]
    exact Ideal.Quotient.eq.1 hab
  have h_surjective : Function.Surjective ((maximalIdeal A • ⊤ : Submodule A B).mkQ ∘ₗ Algebra.linearMap A B) := by
    intro q
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨x, hx⟩ := h (residue B b)
    obtain ⟨a, rfl⟩ := residue_surjective x
    exact ⟨a, (Submodule.Quotient.eq _).2 (h_sub_mem a b hx)⟩
  show Function.Surjective (algebraMap A B)
  exact LinearMap.surjective_of_surjective_comp_mkQ (Algebra.linearMap A B) (maximalIdeal A) (ringJacobson_eq_maximalIdeal A).ge h_surjective

/-- A local homomorphism `A → B` is surjective if `B` is a finite module, its maximal ideal is finitely generated, and the maps on residue
fields and on cotangent spaces are surjective. (Stacks: `IsLocalRing.surjective_of_surjective_mapCotangent`, tag 0E8M) -/
theorem IsLocalRing.surjective_of_surjective_mapCotangent [Module.Finite A B] (hB : (maximalIdeal B).FG)
    (hres : Function.Surjective (ResidueField.map (algebraMap A B)))
    (h : Function.Surjective (Ideal.mapCotangent (maximalIdeal A) (maximalIdeal B) (Algebra.ofId A B)
      (maximalIdeal_comap (algebraMap A B)).ge)) : Function.Surjective (algebraMap A B) :=
  IsLocalRing.surjective_of_map_maximalIdeal_eq (IsLocalRing.map_algebraMap_maximalIdeal hB h) hres

end Paclib
