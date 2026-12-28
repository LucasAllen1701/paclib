/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.RingTheory.AlgebraicIndependent.Basic`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Polynomial in
open scoped _root_.TensorProduct in
/-- An element is transcendental if and only if its powers are linearly independent. (abc-lean:
`transcendental_iff_linearIndependent_pow`) -/
theorem transcendental_iff_linearIndependent_pow {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {t : A} :
    Transcendental R t ↔ LinearIndependent R fun n : ℕ => t ^ n := by
  have powers := linearIndependent_powers_iff_aeval (Algebra.lmul R A t) 1
  have powers' :
      (LinearIndependent R fun n => ((Algebra.lmul R A) (t ^ n)) 1) ↔
        ∀ (p : R[X]), ((Algebra.lmul R A) ((aeval t) p)) 1 = 0 → p = 0 := by
    simpa only [← map_pow, aeval_algHom_apply] using powers
  show Transcendental R t ↔ LinearIndependent R fun n : ℕ => t ^ n
  simpa [transcendental_iff] using powers'.symm

open _root_.IntermediateField _root_.MvPolynomial _root_.Set in
/-- A family is algebraically independent if and only if its monomials are linearly independent.
(abc-lean: `algebraicIndependent_iff_linearIndependent_monomials`) -/
theorem algebraicIndependent_iff_linearIndependent_monomials {ι R A : Type*}
    [CommRing R] [CommRing A] [Algebra R A] {x : ι → A} :
    AlgebraicIndependent R x ↔ LinearIndependent R fun m : ι →₀ ℕ => m.prod fun i n => x i ^ n := by
  have monomials : (fun m : ι →₀ ℕ => m.prod fun i n => x i ^ n) =
      (aeval x).toLinearMap ∘ basisMonomials ι R := by
    ext m
    simp [aeval_monomial]
  show AlgebraicIndependent R x ↔ LinearIndependent R fun m : ι →₀ ℕ => m.prod fun i n => x i ^ n
  rw [monomials]
  exact ⟨fun hx => (basisMonomials ι R).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hx),
    LinearMap.injective_of_linearIndependent (basisMonomials ι R).span_eq⟩

end Paclib
