/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.LinearAlgebra.Matrix.PosDef`.

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

section

open _root_.Matrix
open scoped ComplexOrder
open RCLike (re)
variable {𝕜 n : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
variable [Fintype n]

/-- (crypto-notes: `Matrix.PosSemidef.re_trace_nonneg`) -/
theorem Matrix.PosSemidef.re_trace_nonneg (hA : A.PosSemidef) : 0 ≤ re A.trace := (RCLike.nonneg_iff.1 hA.trace_nonneg).1

/-- (crypto-notes: `Matrix.PosSemidef.of_re_dotProduct_nonneg`) -/
theorem Matrix.PosSemidef.of_re_dotProduct_nonneg (hA : A.IsHermitian) (h : ∀ v, 0 ≤ re (star v ⬝ᵥ A *ᵥ v)) :
    A.PosSemidef :=
  .of_dotProduct_mulVec_nonneg hA fun v => RCLike.nonneg_iff.2 ⟨h v, hA.im_star_dotProduct_mulVec_self v⟩

/-- (crypto-notes: `Matrix.PosDef.of_re_dotProduct_pos`) -/
theorem Matrix.PosDef.of_re_dotProduct_pos (hA : A.IsHermitian) (h : ∀ v, v ≠ 0 → 0 < re (star v ⬝ᵥ A *ᵥ v)) : A.PosDef :=
  .of_dotProduct_mulVec_pos hA fun v hv => RCLike.pos_iff.2 ⟨h v hv, hA.im_star_dotProduct_mulVec_self v⟩

end

section

open _root_.Matrix
open scoped ComplexOrder
open RCLike (re)
variable {𝕜 n : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
variable [Fintype n] [DecidableEq n]

/-- (crypto-notes: `Matrix.PosDef.isUnit_det`) -/
theorem Matrix.PosDef.isUnit_det (hA : A.PosDef) : IsUnit A.det := hA.det_pos.ne'.isUnit

end

open _root_.Matrix _root_.Matrix.PosSemidef in
/-- A real block diagonal matrix with two positive semidefinite blocks is positive semidefinite.
(abc-lean: `Matrix.PosSemidef.fromBlocks_zero`) -/
theorem Matrix.PosSemidef.fromBlocks_zero {ι κ R : Type*} [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    {A : Matrix ι ι R} {B : Matrix κ κ R}
    [Fintype ι] [Fintype κ] (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A 0 0 B).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (hA.isHermitian.fromBlocks (by simp) hB.isHermitian) fun v => by
    simpa [fromBlocks_mulVec, dotProduct] using
      add_nonneg (hA.dotProduct_mulVec_nonneg (v ∘ .inl)) (hB.dotProduct_mulVec_nonneg (v ∘ .inr))

open _root_.Matrix in
/-- A real block diagonal matrix with two positive definite blocks is positive definite.
(abc-lean: `Matrix.PosDef.fromBlocks_zero`) -/
theorem Matrix.PosDef.fromBlocks_zero {ι κ R : Type*} [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    {A : Matrix ι ι R} {B : Matrix κ κ R} [Fintype ι] [Fintype κ] (hA : A.PosDef) (hB : B.PosDef) :
    (fromBlocks A 0 0 B).PosDef := by
  have h_dotProduct (v : ι ⊕ κ → R) : star v ⬝ᵥ (fromBlocks A 0 0 B *ᵥ v) =
      star (v ∘ .inl) ⬝ᵥ (A *ᵥ (v ∘ .inl)) + star (v ∘ .inr) ⬝ᵥ (B *ᵥ (v ∘ .inr)) := by
    simp [fromBlocks_mulVec, dotProduct]
  have h_inr_ne_zero {v : ι ⊕ κ → R} (hv : v ≠ 0) (hl : v ∘ Sum.inl = 0) : v ∘ Sum.inr ≠ 0 := fun hr =>
    hv (funext (Sum.rec (congrFun hl) (congrFun hr)))
  have h_pos_of_inl {v : ι ⊕ κ → R} (hl : v ∘ Sum.inl ≠ 0) : 0 < star v ⬝ᵥ (fromBlocks A 0 0 B *ᵥ v) := by
    rw [h_dotProduct]
    exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hl) (hB.posSemidef.dotProduct_mulVec_nonneg _)
  have h_pos_of_inr {v : ι ⊕ κ → R} (hr : v ∘ Sum.inr ≠ 0) : 0 < star v ⬝ᵥ (fromBlocks A 0 0 B *ᵥ v) := by
    rw [h_dotProduct]
    exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_pos hr)
  have h_pos_of_eq_zero (v : ι ⊕ κ → R) (hv : v ≠ 0) (hl : v ∘ Sum.inl = 0) : 0 < star v ⬝ᵥ (fromBlocks A 0 0 B *ᵥ v) :=
    h_pos_of_inr (h_inr_ne_zero hv hl)
  have h_pos {v : ι ⊕ κ → R} (hv : v ≠ 0) : 0 < star v ⬝ᵥ (fromBlocks A 0 0 B *ᵥ v) := by
    by_cases hl : v ∘ Sum.inl = 0
    · exact h_pos_of_eq_zero v hv hl
    · exact h_pos_of_inl hl
  show (fromBlocks A 0 0 B).PosDef
  exact .of_dotProduct_mulVec_pos (hA.isHermitian.fromBlocks (by simp) hB.isHermitian) fun _ hv => h_pos hv

open _root_.Matrix in
/-- A block diagonal matrix acts on the `j`-th block of a vector by its `j`-th block `A j`.
(abc-lean: `Matrix.blockDiagonal_mulVec_apply`) -/
theorem Matrix.blockDiagonal_mulVec_apply {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [NonUnitalNonAssocSemiring R] (A : ι → Matrix κ κ R) (x : κ × ι → R) (a : κ) (j : ι) :
    (blockDiagonal A *ᵥ x) (a, j) = (A j *ᵥ fun b => x (b, j)) a := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

open _root_.Matrix _root_.Matrix.PosSemidef in
/-- A real block diagonal matrix with positive semidefinite blocks is positive semidefinite.
(abc-lean: `Matrix.PosSemidef.blockDiagonal`) -/
theorem Matrix.PosSemidef.blockDiagonal {ι κ R : Type*} [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R] [Fintype ι] [Fintype κ] [DecidableEq ι]
    {A : ι → Matrix κ κ R} (hA : ∀ j, (A j).PosSemidef) :
    (blockDiagonal A).PosSemidef := by
  have symm : (Matrix.blockDiagonal A).IsHermitian := by
    simp only [IsHermitian, blockDiagonal_conjTranspose, (hA _).isHermitian.eq]
  show (Matrix.blockDiagonal A).PosSemidef
  refine .of_dotProduct_mulVec_nonneg symm fun x => ?_
  simp only [dotProduct, Fintype.sum_prod_type_right, blockDiagonal_mulVec_apply]
  exact Finset.sum_nonneg fun j _ => (hA j).dotProduct_mulVec_nonneg fun b => x (b, j)

open _root_.Matrix _root_.Matrix.PosSemidef _root_.Filter _root_.Topology in
open scoped _root_.ComplexOrder in
/-- **Cauchy–Schwarz** for a positive semidefinite matrix over an ordered ring such as `ℤ` or `ℝ`:
`Q(u, v)² ≤ Q(u, u) Q(v, v)`. (abc-lean: `Matrix.PosSemidef.dotProduct_mulVec_sq_le`) -/
theorem Matrix.PosSemidef.sq_dotProduct_mulVec_le {n R : Type*} [Fintype n] [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [StarRing R] [TrivialStar R] {Q : Matrix n n R}
    (hQ : Q.PosSemidef) (u v : n → R) :
    (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  classical
  have symm : Q.toBilin'.IsSymm := isSymm_toBilin'_iff_isSymm.2 (by simpa using hQ.isHermitian)
  show (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v)
  simpa only [toBilin'_apply'] using Q.toBilin'.apply_sq_le_of_symm
    (fun w => by simpa [toBilin'_apply'] using hQ.dotProduct_mulVec_nonneg w)
    (LinearMap.BilinForm.isSymm_iff.1 symm) u v

/-- A bound for the diagonal of a positive semidefinite matrix bounds all its entries. (abc-lean:
`Matrix.PosSemidef.abs_apply_le`) -/
theorem Matrix.PosSemidef.abs_le {n R : Type*} [Fintype n] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [StarRing R] [TrivialStar R] {H : Matrix n n R} (hH : H.PosSemidef)
    {b : R} (diag_le : ∀ i, H i i ≤ b) (i j : n) :
    |H i j| ≤ b := by
  classical
  have schwarz : H i j ^ 2 ≤ H i i * H j j := by
    simpa using Paclib.Matrix.PosSemidef.sq_dotProduct_mulVec_le hH (Pi.single i 1) (Pi.single j 1)
  have nonneg := hH.diag_nonneg.trans (diag_le i)
  show |H i j| ≤ b
  refine abs_le_of_sq_le_sq ?_ nonneg
  grw [schwarz, diag_le i, diag_le j, sq]
  exact hH.diag_nonneg

open _root_.Matrix in
open scoped _root_.ComplexOrder in
/-- For a positive definite matrix, `Q (Q⁻¹ v) = v`. (abc-lean: `Matrix.PosDef.mulVec_inv_mulVec`)
-/
theorem Matrix.PosDef.mulVec_inv_mulVec {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {Q : Matrix n n 𝕜}
    (hQ : Q.PosDef) (v : n → 𝕜) :
    Q *ᵥ Q⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hQ.isUnit), one_mulVec]

open _root_.Matrix in
/-- **Cauchy–Schwarz** for a positive definite form and its dual: `(v ⬝ᵥ x)² ≤ Q⁻¹(v, v) Q(x, x)`.
(abc-lean: `Matrix.PosDef.dotProduct_sq_le_inv_mul`) -/
theorem Matrix.PosDef.sq_dotProduct_le {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) (v x : n → ℝ) :
    (v ⬝ᵥ x) ^ 2 ≤ (v ⬝ᵥ Q⁻¹ *ᵥ v) * (x ⬝ᵥ Q *ᵥ x) := by
  simpa only [Paclib.Matrix.PosDef.mulVec_inv_mulVec hQ, dotProduct_comm _ v, mul_comm]
    using Paclib.Matrix.PosSemidef.sq_dotProduct_mulVec_le hQ.posSemidef x (Q⁻¹ *ᵥ v)

open _root_.Matrix in
/-- For a positive definite form, the square of the coordinate `x i` is at most `Q⁻¹ i i` times
`Q(x, x)`. (abc-lean: `Matrix.PosDef.sq_apply_le_inv_diag_mul_dotProduct_mulVec`) -/
theorem Matrix.PosDef.sq_le_inv_mul_dotProduct_mulVec {n : Type*} [Fintype n]
    [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q.PosDef) (x : n → ℝ) (i : n) :
    x i ^ 2 ≤ Q⁻¹ i i * (x ⬝ᵥ Q *ᵥ x) := by
  simpa using Paclib.Matrix.PosDef.sq_dotProduct_le hQ (Pi.single i 1) x

open _root_.Matrix in
open scoped _root_.MatrixOrder in
/-- If `Q` is positive definite and `N` positive semidefinite, then `N(x, x) ≤ tr (Q⁻¹ N) Q(x,
x)`. (abc-lean: `Matrix.PosDef.dotProduct_mulVec_le_trace_mul`) -/
theorem Matrix.PosDef.dotProduct_mulVec_le_trace_mul {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} {N : Matrix n n ℝ} (hQ : Q.PosDef) (hN : N.PosSemidef) (x : n → ℝ) :
    x ⬝ᵥ N *ᵥ x ≤ (Q⁻¹ * N).trace * (x ⬝ᵥ Q *ᵥ x) := by
  obtain ⟨B, rfl : N = Bᵀ * B⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hN.nonneg
  calc x ⬝ᵥ (Bᵀ * B) *ᵥ x = ∑ i, (B i ⬝ᵥ x) ^ 2 := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        simp only [sq]
        rfl
    _ ≤ ∑ i, (B i ⬝ᵥ Q⁻¹ *ᵥ B i) * (x ⬝ᵥ Q *ᵥ x) := by grw [Paclib.Matrix.PosDef.sq_dotProduct_le hQ (B _) x]
    _ = (Q⁻¹ * (Bᵀ * B)).trace * (x ⬝ᵥ Q *ᵥ x) := by
        rw [← Finset.sum_mul, ← Matrix.mul_assoc, trace_mul_comm]
        rfl

open _root_.Matrix in
/-- A positive definite form is at least a positive multiple of the standard form. (abc-lean:
`Matrix.PosDef.exists_pos_mul_dotProduct_self_le`) -/
theorem Matrix.PosDef.exists_pos_mul_dotProduct_self_le {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) :
    ∃ c > (0 : ℝ), ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q *ᵥ v := by
  classical
  have le (v : n → ℝ) : v ⬝ᵥ v ≤ Q⁻¹.trace * (v ⬝ᵥ Q *ᵥ v) := by
    simpa using Paclib.Matrix.PosDef.dotProduct_mulVec_le_trace_mul hQ .one v
  have h_of_pos_of_trace_inv_mul_lt_one (c : ℝ) (pos : 0 < c) (small : Q⁻¹.trace * c < 1) : ∃ c > (0 : ℝ), ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q *ᵥ v := by
    refine ⟨c, pos, fun v => ?_⟩
    grw [le v, ← mul_assoc, mul_comm c, small, one_mul]
    exact hQ.posSemidef.dotProduct_mulVec_nonneg v
  show ∃ c > (0 : ℝ), ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q *ᵥ v
  obtain ⟨c, pos, small⟩ := exists_pos_mul_lt one_pos Q⁻¹.trace
  exact h_of_pos_of_trace_inv_mul_lt_one c pos small

open _root_.Matrix in
/-- The ellipsoid `Q(v, v) ≤ b` of a positive definite form is compact. (abc-lean:
`Matrix.PosDef.isCompact_setOf_dotProduct_le`) -/
theorem Matrix.PosDef.isCompact_setOf_dotProduct_le {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) (b : ℝ) :
    IsCompact {v | v ⬝ᵥ Q *ᵥ v ≤ b} := by
  refine (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℝ) √(Q⁻¹ i i * b)).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun v hv i _ => ?_
  rw [mem_closedBall_zero_iff]
  exact Real.abs_le_sqrt
    ((Paclib.Matrix.PosDef.sq_le_inv_mul_dotProduct_mulVec hQ v i).trans
      (mul_le_mul_of_nonneg_left hv hQ.inv.diag_pos.le))

end Paclib
