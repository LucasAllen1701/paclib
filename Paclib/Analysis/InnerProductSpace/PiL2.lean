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
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hι
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := 𝕜) (E := EuclideanSpace 𝕜 n) (by simp)
    (v := Function.extend e (fun i => toLp 2 (v i)) 0) (s := e '' s) (by
      classical
      rw [orthonormal_iff_ite]
      rintro ⟨_, i, hi, rfl⟩ ⟨_, j, hj, rfl⟩
      have := hv i hi j hj
      rw [dotProduct_comm] at this
      simpa [Set.domRestrict_apply, e.injective.extend_apply, EuclideanSpace.inner_eq_star_dotProduct, Subtype.ext_iff,
        e.injective.eq_iff] using this)
  refine ⟨_, Matrix.conjTranspose_mul_self_eq_one_iff_orthonormal.2 (b.orthonormal.comp e e.injective), fun i hi => ?_⟩
  ext a
  simp [hb _ ⟨i, hi, rfl⟩, e.injective.extend_apply]

/-- Every subspace has an orthonormal basis: it is the column space of an isometry. (crypto-notes:
`Matrix.exists_isometry_range_eq`) -/
theorem Matrix.exists_isometry_range_eq (V : Submodule 𝕜 (n → 𝕜)) (hι : Fintype.card ι = Module.finrank 𝕜 V) :
    ∃ U : Matrix n ι 𝕜, Uᴴ * U = 1 ∧ LinearMap.range U.mulVecLin = V := by
  let W := V.map (WithLp.linearEquiv 2 𝕜 (n → 𝕜)).symm.toLinearMap
  have hW : Module.finrank 𝕜 W = Fintype.card ι := by rw [hι]; exact LinearEquiv.finrank_map_eq _ V
  let b := (stdOrthonormalBasis 𝕜 W).reindex (Fintype.equivOfCardEq (by simpa using hW))
  have h := Matrix.conjTranspose_mul_self_eq_one_iff_orthonormal.2 (b.orthonormal.comp_linearIsometry W.subtypeₗᵢ)
  refine ⟨_, h, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [range_mulVecLin, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨x, hx, e⟩ := (b i).2
    change ofLp (b i : EuclideanSpace 𝕜 n) ∈ V
    rw [← e]; exact hx
  · rw [← hι, ← rank_one (R := 𝕜), ← h, rank_conjTranspose_mul_self]; rfl

end Paclib
