/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Set.Finite.Range`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- A function has a finite range if all its values are in one finite set. -/
theorem Set.Finite.range_of_forall_mem {α : Type*} {ι : Sort*} {s : Set α} (hs : Set.Finite s) {f : ι → α} (h : ∀ i, f i ∈ s) :
    (Set.range f).Finite :=
  hs.subset (Set.range_subset_iff.2 h)

/-- (Tau Ceti: `Function.Injective.of_range_eq`) -/
theorem Function.Injective.of_range_eq {ι β : Type*} [Finite ι] {f g : ι → β}
    (hf : Function.Injective f) (h : Set.range f = Set.range g) : Function.Injective g := by
  have e : ι ≃ Set.range g :=
    (Equiv.ofInjective f hf).trans (Equiv.subtypeEquivRight fun x => by rw [h])
  show Function.Injective g
  exact Subtype.val_injective.comp
    ((Finite.injective_iff_surjective_of_equiv e).2 Set.rangeFactorization_surjective)

/-- A function on a finite type is a surjection onto some `Fin m`, followed by an embedding.
(Tau Ceti: `exists_embedding_fin_comp_eq`) -/
theorem Finite.exists_embedding_fin_comp_eq {δ γ : Type*} [Finite δ] (h : δ → γ) :
    ∃ (m : ℕ) (b : Fin m ↪ γ) (g : δ → Fin m), b ∘ g = h ∧ g.Surjective := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range h)
  exact ⟨m, e.symm.toEmbedding.trans (.subtype _), e ∘ Set.rangeFactorization h,
    by ext; simp, e.surjective.comp Set.rangeFactorization_surjective⟩

end Paclib
