/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Paclib.LinearAlgebra.Matrix.ToLin

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.LinearAlgebra.Matrix.Rank`.
-/

namespace Paclib

open Module
open _root_.Matrix
variable {K ι m n : Type*} [Field K] [Fintype n]

/-- **Rank and nullity.** (crypto-notes: `Matrix.rank_add_finrank_ker`) -/
theorem Matrix.rank_add_finrank_ker (A : Matrix m n K) : A.rank + finrank K (LinearMap.ker A.mulVecLin) = Fintype.card n :=
  A.mulVecLin.finrank_range_add_finrank_ker.trans (finrank_fintype_fun_eq_card K)

/-- (crypto-notes: `Matrix.rank_add_le`) -/
theorem Matrix.rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank :=
  (Submodule.finrank_mono (mulVecLin_add A B ▸ LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The rank is at most the number of nonzero rows. (crypto-notes: `Matrix.rank_le_card_of_row_eq_zero`) -/
theorem Matrix.rank_le_card_of_eq_zero {A : Matrix m n K} (s : Finset m) (h : ∀ i ∉ s, A i = 0) : A.rank ≤ s.card :=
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

end Paclib
