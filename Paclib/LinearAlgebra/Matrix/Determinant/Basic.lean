/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Matrix _root_.Set _root_.Module in
/-- **Cauchy–Binet formula**, before the terms are collected into minors of `B`. The sum is over
all maps `J` from the rows of `A` to its columns: the determinant of `A B` is `∑ J, ∏ l, B (J l)
l` times the minor of `A` on the columns `J l`. (abc-lean: `Matrix.det_mul_eq_sum`) -/
theorem Matrix.det_mul_eq_sum {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {κ : Type*}
    [Fintype κ] (A : Matrix ι κ R) (B : Matrix κ ι R) :
    (A * B).det = ∑ J : ι → κ, (∏ l, B (J l) l) * (A.submatrix id J).det := by
  simp [det_apply', Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib,
    Finset.sum_comm (α := Equiv.Perm ι), mul_comm, mul_assoc]

open _root_.Matrix in
/-- A subring that contains the entries of a matrix contains its determinant. (abc-lean:
`Matrix.det_mem_of_forall_mem`) -/
theorem Matrix.det_mem {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    {S : Type*} [SetLike S R] [SubringClass S R] {s : S} {Y : Matrix κ κ R}
    (hY : ∀ i j, Y i j ∈ s) :
    Y.det ∈ s := by
  rw [det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem s _) (prod_mem fun i _ => hY (σ i) i)

open _root_.Matrix in
/-- A subring that contains the entries of a matrix contains those of its adjugate. (abc-lean:
`Matrix.adjugate_apply_mem`) -/
theorem Matrix.adjugate_apply_mem {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    {S : Type*} [SetLike S R] [SubringClass S R] {s : S} {Y : Matrix κ κ R}
    (hY : ∀ i j, Y i j ∈ s) (i j) :
    Y.adjugate i j ∈ s := by
  rw [adjugate_apply]
  exact det_mem (by simp [updateRow_apply, Pi.single_apply, ite_mem, hY])

open _root_.Matrix _root_.Matrix.BlockTriangular in
/-- A matrix that agrees with a block triangular matrix `B` in and below the diagonal blocks has
the same determinant as `B`. (abc-lean: `Matrix.BlockTriangular.det_congr`) -/
theorem Matrix.BlockTriangular.det_congr {ι : Type*} {R α : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] [LinearOrder α] {A B : Matrix ι ι R} {b : ι → α} (hB : B.BlockTriangular b)
    (eq : ∀ i j, b j ≤ b i → A i j = B i j) :
    A.det = B.det := by
  have hA : A.BlockTriangular b := fun i j lt => (eq i j lt.le).trans (hB lt)
  have blocks (a : α) : A.toSquareBlock b a = B.toSquareBlock b a :=
    Matrix.ext fun i j => eq i j (j.2.trans i.2.symm).le
  show A.det = B.det
  simp only [hA.det, hB.det, blocks]

open _root_.Matrix in
/-- If every nonzero entry `t i j` off the diagonal has `level j < level i`, then the determinant
of `t` is the product of its diagonal entries. The levels need only be partially ordered.
(abc-lean: `Matrix.det_eq_prod_diag_of_triangular`) -/
theorem Matrix.det_eq_prod_diag_of_triangular {ι : Type*} {R α : Type*} [CommRing R]
    [PartialOrder α] [Fintype ι] [DecidableEq ι] {t : Matrix ι ι R} (level : ι → α)
    (triangular : ∀ i j, t i j ≠ 0 → i = j ∨ level j < level i) :
    t.det = ∏ i, t i i := by
  have h_not_lt (i j : ι) (le : toLinearExtension (level i) ≤ toLinearExtension (level j)) :
      ¬level j < level i :=
    fun lt => (toLinearExtension.monotone.strictMono_of_injective Function.injective_id lt).not_ge le
  have h_eq_diagonal (i j : ι) (not_lt : ¬level j < level i) :
      t i j = diagonal (fun i => t i i) i j := by
    grind [diagonal_apply]
  show t.det = ∏ i, t i i
  rw [← det_diagonal]
  exact Paclib.Matrix.BlockTriangular.det_congr
    (blockTriangular_diagonal (b := OrderDual.toDual ∘ toLinearExtension ∘ level) _)
    fun i j le => h_eq_diagonal i j (h_not_lt i j le)

end Paclib
