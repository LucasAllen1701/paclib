/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Analysis.InnerProductSpace.PiL2`.
-/

namespace Paclib

open _root_.Matrix WithLp
open scoped ComplexOrder
variable {𝕜 n ι : Type*} [RCLike 𝕜] [Fintype n] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `Uᴴ * U = 1` says that the columns of `U` are an orthonormal family. -/
theorem Matrix.conjTranspose_mul_self_eq_one_iff_orthonormal {v : ι → EuclideanSpace 𝕜 n} :
    (of fun a i => v i a)ᴴ * (of fun a i => v i a) = 1 ↔ Orthonormal 𝕜 v := by
  simp [orthonormal_iff_ite, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, mul_comm]

/-- An orthonormal family extends to a longer one, as long as the dimension allows. (crypto-notes:
`Matrix.exists_isometry_extension`) -/
theorem Matrix.exists_isometry_extension (hι : Fintype.card ι ≤ Fintype.card n) (s : Finset ι) (v : ι → n → 𝕜)
    (hv : ∀ i ∈ s, ∀ j ∈ s, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) :
    ∃ U : Matrix n ι 𝕜, Uᴴ * U = 1 ∧ ∀ i ∈ s, Uᵀ i = v i := by
  have h_orthonormal_domRestrict (e : ι ↪ n) : Orthonormal 𝕜 ((e '' s).domRestrict (Function.extend e (fun i => toLp 2 (v i)) 0)) := by
    classical
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, hi, rfl⟩ ⟨_, j, hj, rfl⟩
    simpa [Set.domRestrict_apply, e.injective.extend_apply, EuclideanSpace.inner_eq_star_dotProduct, Subtype.ext_iff,
      e.injective.eq_iff] using (dotProduct_comm _ _).trans (hv i hi j hj)
  have h_transpose_of (e : ι ↪ n) (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n))
      (hb : ∀ k ∈ e '' s, b k = Function.extend e (fun i => toLp 2 (v i)) 0 k) (i : ι) (hi : i ∈ s) :
      (of fun a i => b (e i) a)ᵀ i = v i := by
    ext a
    simp [hb _ ⟨i, hi, rfl⟩, e.injective.extend_apply]
  show ∃ U : Matrix n ι 𝕜, Uᴴ * U = 1 ∧ ∀ i ∈ s, Uᵀ i = v i
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hι
  obtain ⟨b, hb⟩ := (h_orthonormal_domRestrict e).exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨_, Matrix.conjTranspose_mul_self_eq_one_iff_orthonormal.2 (b.orthonormal.comp e e.injective), h_transpose_of e b hb⟩

/-- Every subspace has an orthonormal basis: it is the column space of an isometry. (crypto-notes:
`Matrix.exists_isometry_range_eq`) -/
theorem Matrix.exists_isometry_range_eq (V : Submodule 𝕜 (n → 𝕜)) (hι : Fintype.card ι = Module.finrank 𝕜 V) :
    ∃ U : Matrix n ι 𝕜, Uᴴ * U = 1 ∧ LinearMap.range U.mulVecLin = V := by
  let W := V.map (WithLp.linearEquiv 2 𝕜 (n → 𝕜)).symm.toLinearMap
  have h_finrank_subtype_mem : Module.finrank 𝕜 W = Fintype.card ι := (LinearEquiv.finrank_map_eq _ V).trans hι.symm
  let b := (stdOrthonormalBasis 𝕜 W).reindex (Fintype.equivOfCardEq (by simpa using h_finrank_subtype_mem))
  let U : Matrix n ι 𝕜 := of fun a i => (b i : EuclideanSpace 𝕜 n) a
  have h_conjTranspose_mul : Uᴴ * U = 1 :=
    Matrix.conjTranspose_mul_self_eq_one_iff_orthonormal.2 (b.orthonormal.comp_linearIsometry W.subtypeₗᵢ)
  have h_ofLp_mem (i : ι) : ofLp (b i : EuclideanSpace 𝕜 n) ∈ V := (b i).2.elim fun _ ⟨hx, e⟩ => e ▸ hx
  have h_range_mulVecLin_le : LinearMap.range U.mulVecLin ≤ V := by
    rw [range_mulVecLin, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h_ofLp_mem i
  have finrank_eq : Module.finrank 𝕜 (LinearMap.range U.mulVecLin) = Module.finrank 𝕜 V := by
    rw [← hι, ← rank_one (R := 𝕜), ← h_conjTranspose_mul, rank_conjTranspose_mul_self]; rfl
  show ∃ U : Matrix n ι 𝕜, Uᴴ * U = 1 ∧ LinearMap.range U.mulVecLin = V
  exact ⟨U, h_conjTranspose_mul, Submodule.eq_of_le_of_finrank_eq h_range_mulVecLin_le finrank_eq⟩

end Paclib
