/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Matrix in
/-- A matrix is invertible if its image under a local ring homomorphism is. (abc-lean:
`Matrix.isUnit_of_map`) -/
theorem Matrix.isUnit_of_map {A B ι : Type*} [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι]
    (f : B →+* A) [IsLocalHom f] {M : Matrix ι ι B} (unit : IsUnit (M.map f)) :
    IsUnit M := by
  rwa [isUnit_iff_isUnit_det, ← isUnit_map_iff f, f.map_det, ← isUnit_iff_isUnit_det]

/-- Let a space `W` of matrices be stable under left multiplication by `X`. If it contains `X z`,
it contains `det X • z`. (abc-lean: `Matrix.det_smul_mem`) -/
theorem Matrix.det_smul_mem {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    {W : Submodule A (Matrix ι ι A)} {X z : Matrix ι ι A} (keeps : ∀ w ∈ W, X * w ∈ W)
    (mem : X * z ∈ W) :
    X.det • z ∈ W := by
  have cayleyHamilton : X.charpoly.divX.aeval X * X = -X.charpoly.coeff 0 • 1 := by
    simpa [Algebra.algebraMap_eq_smul_one, Matrix.aeval_self_charpoly, add_eq_zero_iff_eq_neg] using
      congr(Polynomial.aeval X $(X.charpoly.divX_mul_X_add))
  have multiple := Polynomial.aeval_apply_smul_mem_of_le_comap' mem X.charpoly.divX X keeps
  have multiple' : X.charpoly.coeff 0 • z ∈ W := by
    rwa [smul_eq_mul, ← mul_assoc, cayleyHamilton, smul_one_mul, neg_smul, neg_mem_iff] at multiple
  show X.det • z ∈ W
  rw [X.det_eq_sign_charpoly_coeff, mul_smul]
  exact W.smul_mem _ multiple'

/-- The inverse of an invertible matrix over a commutative ring is a polynomial in the matrix.
(abc-lean: `Matrix.GeneralLinearGroup.inv_mem_adjoin`) -/
theorem Matrix.GeneralLinearGroup.inv_mem_adjoin {A ι : Type*} [CommRing A] [Fintype ι]
    [DecidableEq ι] (g : GL ι A) :
    g⁻¹.1 ∈ Algebra.adjoin A {g.1} :=
  ((Algebra.adjoin A {g.1}).toSubmodule.smul_mem_iff_of_isUnit (Matrix.isUnits_det_units g)).1 <|
    Matrix.det_smul_mem (fun _ => Subalgebra.mul_mem _ (Algebra.self_mem_adjoin_singleton A _))
      (by simp)

/-- A product of matrices with entries in a subring `T` has its entries in `T`. It is enough that `T` is closed under sums and
products. (abc-lean: `Matrix.mul_apply_mem`, there for commutative rings) -/
theorem Matrix.mul_apply_mem {A : Type*} [NonUnitalNonAssocSemiring A] {σ κ μ ν : Type*} [SetLike σ A]
    [NonUnitalSubsemiringClass σ A] {T : σ} [Fintype μ] {M : Matrix κ μ A} {N : Matrix μ ν A}
    (hM : ∀ i k, M i k ∈ T) (hN : ∀ k j, N k j ∈ T) (i : κ) (j : ν) :
    (M * N) i j ∈ T :=
  sum_mem (t := Finset.univ) fun k _ => mul_mem (hM i k) (hN k j)

/-- The entry `(i, j)` of `M * N` is zero if for every `k` one of `M i k` and `N k j` is zero.
(abc-lean: `Matrix.mul_apply_eq_zero`, there for commutative rings) -/
theorem Matrix.mul_apply_eq_zero {A : Type*} [NonUnitalNonAssocSemiring A] {κ μ ν : Type*} [Fintype μ]
    {M : Matrix κ μ A} {N : Matrix μ ν A} {i : κ} {j : ν} (h : ∀ k, M i k = 0 ∨ N k j = 0) :
    (M * N) i j = 0 :=
  Finset.sum_eq_zero fun k _ => by rcases h k with h | h <;> simp [h]

end Paclib
