/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Paclib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Rank
import Paclib.LinearAlgebra.Matrix.ToLin

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.LinearAlgebra.Matrix.Rank`.

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Module
open _root_.Matrix
variable {K ι m n : Type*} [Field K] [Fintype n]

/-- **Rank and nullity.** (crypto-notes: `Matrix.rank_add_finrank_ker`) -/
theorem Matrix.rank_add_finrank_ker (A : Matrix m n K) : A.rank + finrank K (LinearMap.ker A.mulVecLin) = Fintype.card n :=
  A.mulVecLin.finrank_range_add_finrank_ker.trans (finrank_fintype_fun_eq_card K)

/-- (crypto-notes: `Matrix.rank_add_le`) -/
theorem Matrix.rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank :=
  (Submodule.finrank_mono (mulVecLin_add A B ▸ LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The rank is at most the number of nonzero rows. (crypto-notes: `Matrix.rank_le_card_of_row_eq_zero`) -/
theorem Matrix.rank_le_card_of_eq_zero {R : Type*} [CommSemiring R] [StrongRankCondition R] {A : Matrix m n R} (s : Finset m)
    (h : ∀ i ∉ s, A i = 0) : A.rank ≤ s.card :=
  A.rank_le_card_of_support_subset s (Function.support_subset_iff'.2 h)

/-- (crypto-notes: `Matrix.rank_le_iff_exists_mul`) -/
theorem Matrix.rank_le_iff {A : Matrix m n K} {r : ℕ} :
    A.rank ≤ r ↔ ∃ (B : Matrix m (Fin r) K) (C : Matrix (Fin r) n K), A = B * C := by
  have h_exists_of_rank_le (h : A.rank ≤ r) : ∃ (g : LinearMap.range A.mulVecLin →ₗ[K] Fin r → K)
      (g' : (Fin r → K) →ₗ[K] LinearMap.range A.mulVecLin), g' ∘ₗ g = LinearMap.id :=
    ((_root_.finrank_le_iff_exists_linearMap (R := K) (M := LinearMap.range A.mulVecLin) (M' := Fin r → K)).1
      (h.trans_eq (by simp))).imp fun g hg => g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hg)
  have h_mulVecLin_toMatrix' (g : LinearMap.range A.mulVecLin →ₗ[K] Fin r → K) (g' : (Fin r → K) →ₗ[K] LinearMap.range A.mulVecLin)
      (hg : g' ∘ₗ g = LinearMap.id) (x : n → K) :
      (LinearMap.toMatrix' ((LinearMap.range A.mulVecLin).subtype ∘ₗ g')).mulVecLin (g ⟨_, x, rfl⟩) = A.mulVecLin x := by
    rw [← toLin'_apply', toLin'_toMatrix']
    exact congrArg Subtype.val (LinearMap.congr_fun hg _)
  have range_le (g : LinearMap.range A.mulVecLin →ₗ[K] Fin r → K) (g' : (Fin r → K) →ₗ[K] LinearMap.range A.mulVecLin)
      (hg : g' ∘ₗ g = LinearMap.id) : LinearMap.range A.mulVecLin ≤
        LinearMap.range (LinearMap.toMatrix' ((LinearMap.range A.mulVecLin).subtype ∘ₗ g')).mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact ⟨g ⟨_, x, rfl⟩, h_mulVecLin_toMatrix' g g' hg x⟩
  show A.rank ≤ r ↔ ∃ (B : Matrix m (Fin r) K) (C : Matrix (Fin r) n K), A = B * C
  exact ⟨fun h => (h_exists_of_rank_le h).elim fun g ⟨g', hg⟩ => ⟨_, Matrix.range_mulVecLin_le_range_mulVecLin_iff.1 (range_le g g' hg)⟩,
    fun ⟨B, C, h⟩ => h ▸ (rank_mul_le_left B C).trans (by simpa using B.rank_le_card_width)⟩

/-- A triangular submatrix with nonzero diagonal bounds the rank from below. The order is given by a weight `w`.
(crypto-notes: `Matrix.card_le_rank_of_triangular`) -/
theorem Matrix.card_le_rank {α : Type*} [Fintype ι] [LinearOrder α] {A : Matrix m n K} (f : ι → m) (c : ι → n)
    (w : ι → α) (diag : ∀ i, A (f i) (c i) ≠ 0) (tri : ∀ i j, i ≠ j → A (f i) (c j) ≠ 0 → w i < w j) :
    Fintype.card ι ≤ A.rank := by
  classical
  have h_exists_of_ne_zero (v : ι → K) (hv : v ≠ 0) : ∃ i, v i ≠ 0 ∧ ∀ j, v j ≠ 0 → w j ≤ w i := by
    simpa using ({k | v k ≠ 0} : Finset ι).exists_max_image w (by simpa [Finset.filter_nonempty_iff] using Function.ne_iff.1 hv)
  have h_mulVec_submatrix_ne_zero (v : ι → K) (i : ι) (hi : v i ≠ 0) (max : ∀ j, v j ≠ 0 → w j ≤ w i) : (A.submatrix f c *ᵥ v) i ≠ 0 :=
    (Fintype.sum_eq_single (f := fun j => A (f i) (c j) * v j) i fun j hj => by_contra fun h =>
      (tri i j hj.symm (left_ne_zero_of_mul h)).not_ge (max j (right_ne_zero_of_mul h))).trans_ne (mul_ne_zero (diag i) hi)
  have h_ker_mulVecLin_submatrix : LinearMap.ker (A.submatrix f c).mulVecLin = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv => by_contra fun h =>
    (h_exists_of_ne_zero v h).elim fun i hi => h_mulVec_submatrix_ne_zero v i hi.1 hi.2 (congrFun hv i)
  have h_rank_submatrix : (A.submatrix f c).rank = Fintype.card ι := by
    rw [← Matrix.rank_add_finrank_ker (A.submatrix f c), h_ker_mulVecLin_submatrix, finrank_bot, add_zero]
  show Fintype.card ι ≤ A.rank
  exact h_rank_submatrix.ge.trans (rank_submatrix_le A f c)

open _root_.LinearIndependent _root_.Matrix _root_.Module _root_.Function in
/-- Over a domain, a square matrix with linearly independent rows has nonzero determinant.
(abc-lean: `LinearIndependent.det_ne_zero`) -/
theorem LinearIndependent.det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
    [CommRing R] [IsDomain R] {v : ι → ι → R} (hv : LinearIndependent R v) :
    (of v).det ≠ 0 :=
  nonsingular_iff_det_ne_zero.1 (.of_linearIndependent_row hv)

open _root_.Matrix in
/-- Among vectors that span `K ^ ι` one can choose the rows of a square matrix with nonzero
determinant. (abc-lean: `Matrix.exists_det_ne_zero_of_span_eq_top`) -/
theorem Matrix.exists_det_ne_zero_of_span_eq_top {α ι K : Type*} [Fintype ι] [Field K]
    [DecidableEq ι] {g : α → ι → K} (span_eq : Submodule.span K (Set.range g) = ⊤) :
    ∃ p : ι → α, (of fun i => g (p i)).det ≠ 0 := by
  have h_of_eq (e : Basis ι K (ι → K)) (p : ι → α) (eq : ∀ (i : ι), g (p i) = e i) :
      ∃ (p : ι → α), (of fun (i : ι) => g (p i)).det ≠ 0 := by
    use p
    simpa only [eq] using! Paclib.LinearIndependent.det_ne_zero e.linearIndependent
  have h_of_mem_range (e : Basis ι K (ι → K)) (mem : ∀ (i : ι), e i ∈ Set.range g) : ∃ (p : ι → α), (of fun (i : ι) => g (p i)).det ≠ 0 := by
    choose p eq using mem
    exact h_of_eq e p eq
  show ∃ (p : ι → α), (of fun (i : ι) => g (p i)).det ≠ 0
  obtain ⟨e, mem⟩ := Paclib.Module.Basis.exists_forall_mem_of_span_eq_top (Pi.basisFun K ι) span_eq
  exact h_of_mem_range e mem

open _root_.Matrix in
/-- Vectors are linearly independent if and only if some maximal minor is nonzero. (abc-lean:
`linearIndependent_iff_exists_det_ne_zero`) -/
theorem linearIndependent_iff_exists_det_ne_zero {α ι K : Type*} [Fintype ι] [Field K]
    [DecidableEq ι] {v : ι → α → K} :
    LinearIndependent K v ↔ ∃ r : ι → α, (of fun i j => v i (r j)).det ≠ 0 := by
  refine ⟨fun independent => ?_, fun ⟨r, det_ne⟩ =>
    (linearIndependent_rows_of_det_ne_zero det_ne).of_comp (LinearMap.funLeft K K r)⟩
  obtain ⟨r, det_ne⟩ :=
    Matrix.exists_det_ne_zero_of_span_eq_top (span_flip_eq_top_iff_linearIndependent.2 independent)
  exact ⟨r, by rwa [← det_transpose]⟩

open _root_.Matrix in
/-- If a set `s` of vectors spans a space of finite dimension at least `r`, then some `r` members
of `s` are the columns of a matrix with a nonzero minor of size `r`. (abc-lean:
`Matrix.exists_det_ne_zero_of_le_finrank`) -/
theorem Matrix.exists_det_ne_zero_of_le_finrank {α K : Type*} [Field K] {s : Set (α → K)} {r : ℕ}
    [FiniteDimensional K (Submodule.span K s)] (le : r ≤ Module.finrank K (Submodule.span K s)) :
    ∃ c : Fin r → α → K, (∀ j, c j ∈ s) ∧ ∃ row : Fin r → α, (of fun i j => c j (row i)).det ≠ 0 := by
  obtain ⟨b, mem, -, independent⟩ := Submodule.exists_fun_fin_finrank_span_eq K s
  obtain ⟨row, det_ne⟩ :=
    linearIndependent_iff_exists_det_ne_zero.1 (independent.comp _ (Fin.castLE_injective le))
  exact ⟨_, fun _ => mem _, row, (det_transpose _).symm.trans_ne det_ne⟩

open _root_.Matrix _root_.Module _root_.Function in
/-- **Rank and minors.** A matrix over a field has rank at least `r` if and only if it has a
nonzero minor of size `r`. (abc-lean: `Matrix.le_rank_iff_exists_submatrix_det_ne_zero`) -/
theorem Matrix.le_rank_iff_exists_submatrix_det_ne_zero {α ι K : Type*} [Fintype ι] [Field K]
    {A : Matrix α ι K} {r : ℕ} :
    r ≤ A.rank ↔ ∃ (row : Fin r → α) (col : Fin r → ι), (A.submatrix row col).det ≠ 0 := by
  have h_finite : FiniteDimensional K ↥(Submodule.span K (Set.range A.col)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range A.col)
  have h_exists_of_col (c : Fin r → α → K) (row : Fin r → α) (col : Fin r → ι)
      (det_ne : (of fun i j => c j (row i)).det ≠ 0) (eq : ∀ j, A.col (col j) = c j) :
      ∃ (row : Fin r → α) (col : Fin r → ι), (A.submatrix row col).det ≠ 0 := by
    use row, col
    simpa only [← eq] using! det_ne
  have h_exists_col (le : r ≤ A.rank) : ∃ (c : Fin r → α → K) (row : Fin r → α) (col : Fin r → ι),
      (of fun i j => c j (row i)).det ≠ 0 ∧ ∀ j, A.col (col j) = c j := by
    simpa [Classical.skolem, and_comm] using
      exists_det_ne_zero_of_le_finrank (le.trans_eq A.rank_eq_finrank_span_cols)
  have h_exists (le : r ≤ A.rank) :
      ∃ (row : Fin r → α) (col : Fin r → ι), (A.submatrix row col).det ≠ 0 := by
    obtain ⟨c, row, col, det_ne, eq⟩ := h_exists_col le
    exact h_exists_of_col c row col det_ne eq
  have h_le (row : Fin r → α) (col : Fin r → ι) (det_ne : (A.submatrix row col).det ≠ 0) :
      r ≤ A.rank := by
    simpa [rank_of_det_ne_zero det_ne] using rank_submatrix_le A row col
  show r ≤ A.rank ↔ ∃ (row : Fin r → α) (col : Fin r → ι), (A.submatrix row col).det ≠ 0
  exact ⟨h_exists, fun ⟨row, col, det_ne⟩ => h_le row col det_ne⟩

open _root_.Matrix in
/-- One has `N = M A` for some `A` if and only if the columns of `N` lie in the image of `M`.
(abc-lean: `Matrix.exists_eq_mul_iff_forall_col_mem`) -/
theorem Matrix.exists_eq_mul_iff_forall_col_mem {R m n r : Type*} [CommSemiring R] [Fintype r]
    {M : Matrix m r R} {N : Matrix m n R} :
    (∃ A : Matrix r n R, N = M * A) ↔ ∀ j, N.col j ∈ M.mulVecLin.range := by
  have h_exists_eq_mul : (∀ (j : n), N.col j ∈ M.mulVecLin.range) → ∃ A, N = M * A := by
    intro mem
    choose v hv using mem
    exact ⟨(of v)ᵀ, ext fun i j => (congrFun (hv j) i).symm⟩
  show (∃ A : Matrix r n R, N = M * A) ↔ ∀ j, N.col j ∈ M.mulVecLin.range
  constructor
  · rintro ⟨A, rfl⟩ j
    exact ⟨A.col j, rfl⟩
  · exact h_exists_eq_mul

open _root_.Matrix in
/-- If the column space of `N` lies in that of `M`, then `N = M A` for some `A`. (abc-lean:
`Matrix.exists_mul_eq_of_range_mulVecLin_le`) -/
theorem Matrix.exists_mul_eq_of_range_mulVecLin_le {R m n r : Type*} [CommSemiring R] [Fintype n]
    [Fintype r] {M : Matrix m r R} {N : Matrix m n R} (le : N.mulVecLin.range ≤ M.mulVecLin.range)
    :
    ∃ A : Matrix r n R, M * A = N := by
  classical
  simpa only [eq_comm] using exists_eq_mul_iff_forall_col_mem.2 fun j =>
    le ⟨Pi.single j 1, N.mulVec_single_one j⟩

end Paclib
