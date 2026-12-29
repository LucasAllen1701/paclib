/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.LinearAlgebra.Matrix.ToLin`.

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open Module
open _root_.Matrix
variable {K ι m n o : Type*} [Field K] [Fintype n]

/-- The columns of `B` lie in the column space of `A` exactly when `B = A X` for some `X`. (crypto-notes:
`Matrix.range_mulVecLin_le_iff`) -/
theorem Matrix.range_mulVecLin_le_range_mulVecLin_iff [Fintype o] {A : Matrix m n K} {B : Matrix m o K} :
    LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin ↔ ∃ X : Matrix n o K, B = A * X := by
  have col (h : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin) (j : o) : ∃ x, A.mulVecLin x = B.col j :=
    h (B.range_mulVecLin ▸ Submodule.subset_span ⟨j, rfl⟩)
  show LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin ↔ ∃ X : Matrix n o K, B = A * X
  exact ⟨fun h => (Classical.skolem.1 (col h)).elim fun x hx =>
      ⟨of fun k j => x j k, ext fun i j => (congrFun (hx j) i).symm⟩,
    fun ⟨X, h⟩ => h ▸ mulVecLin_mul A X ▸ LinearMap.range_comp_le_range _ _⟩

/-- A matrix with independent rows has a right inverse. (crypto-notes: `Cryptography.Noise.exists_rightInverse`) -/
theorem exists_mul_eq_one {κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {B : Matrix ι κ K}
    (h : ∀ s, Bᵀ *ᵥ s = 0 → s = 0) : ∃ G : Matrix κ ι K, B * G = 1 := by
  have h_toMatrix'_mul_transpose (g : (κ → K) →ₗ[K] ι → K) (hg : g ∘ₗ Bᵀ.mulVecLin = LinearMap.id) : LinearMap.toMatrix' g * Bᵀ = 1 := by
    simpa [LinearMap.toMatrix'_comp, ← toLin'_apply'] using congrArg LinearMap.toMatrix' hg
  have h_mul_transpose (C : Matrix ι κ K) (hC : C * Bᵀ = 1) : B * Cᵀ = 1 :=
    transpose_injective (by rw [transpose_mul, transpose_transpose, hC, transpose_one])
  show ∃ G : Matrix κ ι K, B * G = 1
  obtain ⟨g, hg⟩ := Bᵀ.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  exact ⟨_, h_mul_transpose _ (h_toMatrix'_mul_transpose g hg)⟩

open _root_.Matrix _root_.Module in
/-- Let `f : R → S` be a ring homomorphism. A matrix over `S` that takes vectors with entries in
the image of `f` to such vectors has its entries there: its columns are the images of the unit
vectors. (abc-lean: `Matrix.exists_map_eq_of_mulVec_comp`) -/
theorem Matrix.exists_map_eq_of_mulVec_comp {ι κ : Type*} [Fintype ι] {R S : Type*} [NonAssocSemiring R]
    [NonAssocSemiring S] (f : R →+* S) {A : Matrix κ ι S} (maps : ∀ a, ∃ c, f ∘ c = A *ᵥ f ∘ a) :
    ∃ B : Matrix κ ι R, B.map f = A := by
  classical
  choose column eq using fun j => maps (Pi.single j 1)
  exact ⟨(of column)ᵀ, ext fun i j => by
    simpa [mulVec, dotProduct, Pi.single_apply, apply_ite f] using congrFun (eq j) i⟩

open _root_.Matrix in
/-- A matrix that is injective on vectors can be cancelled on the left. (abc-lean:
`Matrix.mul_left_cancel_of_mulVec_injective`) -/
theorem Matrix.mul_left_cancel_of_mulVec_injective {l m n : Type*} [Fintype m] {R : Type*}
    [NonUnitalNonAssocSemiring R] {A : Matrix l m R} (injective : Function.Injective A.mulVec) {X Y : Matrix m n R}
    (mul_eq : A * X = A * Y) :
    X = Y :=
  ext_col fun j => injective (funext fun i => congrFun₂ mul_eq i j)

end Paclib
