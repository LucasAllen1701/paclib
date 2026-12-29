/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.LinearAlgebra.Matrix.Polynomial`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Module _root_.Module.End _root_.Polynomial in
/-- If a linear map `T` intertwines two endomorphisms, it intertwines their polynomials.
(abc-lean: `Module.End.apply_aeval`, there for modules over a ring) -/
theorem Module.End.map_aeval {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] {f : End R V} {g : End R W} {T : V →ₗ[R] W}
    (eq : ∀ v, T (f v) = g (T v)) (p : R[X]) (v : V) :
    T (aeval f p v) = aeval g p (T v) :=
  (LinearMap.ofAEval f ((AEval'.of g).toLinearMap ∘ₗ T)
    fun x => by simp [AEval'.X_smul_of, eq]).map_smul p (AEval'.of f v)

open _root_.Matrix _root_.Polynomial in
/-- Applying a ring homomorphism to the entries of `p(A)` is the same as applying it to the
entries of `A` and the coefficients of `p`. (abc-lean: `Matrix.map_aeval`) -/
theorem Matrix.map_aeval {ι : Type*} [Fintype ι] [DecidableEq ι] {R S : Type*} [CommSemiring R]
    [CommSemiring S] {A : Matrix ι ι R} (φ : R →+* S) (p : R[X]) :
    (aeval A p).map φ = aeval (A.map φ) (p.map φ) :=
  map_aeval_eq_aeval_map (ψ := φ.mapMatrix)
    (RingHom.ext fun c => by simp [algebraMap_eq_diagonal, Pi.algebraMap_def]) p A

open _root_.Matrix _root_.Polynomial in
/-- A polynomial in the linear map of a matrix is the linear map of that polynomial in the matrix.
(abc-lean: `Matrix.aeval_mulVecLin`) -/
theorem Matrix.aeval_mulVecLin {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
    [CommSemiring R] (A : Matrix ι ι R) (p : R[X]) :
    aeval A.mulVecLin p = (aeval A p).mulVecLin :=
  aeval_algHom_apply toLinAlgEquiv' A p

/-- If `A X = X B`, then `A ^ m X = X B ^ m` for every `m`. (abc-lean:
`Matrix.pow_mul_eq_mul_pow_of_mul_eq_mul`) -/
theorem Matrix.pow_mul_eq_mul_pow_of_mul_eq_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {S : Type*} [Semiring S] {A : Matrix ι ι S} {B : Matrix κ κ S}
    {X : Matrix ι κ S} (intertwines : A * X = X * B) (m : ℕ) :
    A ^ m * X = X * B ^ m := by
  have h_zero : A ^ 0 * X = X * B ^ 0 := by
    simp
  have h_succ (m : ℕ) (ih : A ^ m * X = X * B ^ m) : A ^ (m + 1) * X = X * B ^ (m + 1) := by
    rw [pow_succ, Matrix.mul_assoc, intertwines, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ]
  show A ^ m * X = X * B ^ m
  induction m with
  | zero => exact h_zero
  | succ m ih => exact h_succ m ih

open _root_.Matrix _root_.Polynomial in
/-- If `A X = X B`, then `p(A) X = X p(B)` for every polynomial `p`. (abc-lean:
`Matrix.aeval_intertwine`) -/
theorem Matrix.aeval_intertwine {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {R S : Type*} [CommSemiring R] [CommSemiring S] {A : Matrix ι ι S}
    {B : Matrix κ κ S} {X : Matrix ι κ S} [Algebra R S] (intertwines : A * X = X * B)
    (p : Polynomial R) :
    aeval A p * X = X * aeval B p := by
  simp only [aeval_eq_sum_range, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    pow_mul_eq_mul_pow_of_mul_eq_mul intertwines]

open _root_.Matrix _root_.Polynomial in
/-- If `A v = a v`, then `p(A) v = p(a) v`. (abc-lean: `Matrix.aeval_mulVec_eq_eval_smul`) -/
theorem Matrix.aeval_mulVec_eq_eval_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type*}
    [CommRing S] {A : Matrix ι ι S} {v : ι → S} {a : S} (eigen : A *ᵥ v = a • v) (p : S[X]) :
    aeval A p *ᵥ v = p.eval a • v := by
  simpa [aeval_mulVecLin] using Module.End.aeval_apply_of_mem_apply_eq_smul (f := A.mulVecLin) eigen

end Paclib
