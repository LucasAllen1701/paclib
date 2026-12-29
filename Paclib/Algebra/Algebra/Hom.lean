/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Algebra.Hom`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.AlgHom _root_.IntermediateField _root_.Set in
/-- A homomorphism of algebras with values in the image of an injective one factors through it.
(abc-lean: `AlgHom.exists_comp_eq_of_forall_mem_range`) -/
theorem AlgHom.exists_comp_eq_of_forall_mem_range {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Semiring C] [Algebra R A] [Algebra R B] [Algebra R C] {j : B →ₐ[R] C}
    (injective : Function.Injective j) (f : A →ₐ[R] C) (mem : ∀ a, f a ∈ j.range) :
    ∃ g : A →ₐ[R] B, ∀ a, j (g a) = f a :=
  let e := AlgEquiv.ofInjective j injective
  ⟨e.symm.toAlgHom.comp (f.codRestrict j.range mem),
    fun _ => congrArg Subtype.val (e.apply_symm_apply _)⟩

/-- A homomorphism with values in the image of an injective homomorphism factors through it.
(abc-lean: `RingHom.exists_comp_eq_of_forall_mem_range`) -/
theorem RingHom.exists_comp_eq_of_forall_mem_range {A B C : Type*} [Ring A] [Ring B] [Ring C]
    {j : B →+* C} (injective : Function.Injective j) (f : A →+* C) (mem : ∀ a, ∃ b, j b = f a) :
    ∃ g : A →+* B, ∀ a, j (g a) = f a :=
  have ⟨g, hg⟩ := Paclib.AlgHom.exists_comp_eq_of_forall_mem_range (j := j.toIntAlgHom) injective f.toIntAlgHom mem
  ⟨g, hg⟩

end Paclib
