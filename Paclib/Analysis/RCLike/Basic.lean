/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Data.Matrix.Mul

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Analysis.RCLike.Basic`.
-/

namespace Paclib

section

open _root_.Matrix
open scoped ComplexOrder
open RCLike (re)
variable {𝕜 n : Type*} [RCLike 𝕜]
variable [Fintype n]

/-- (crypto-notes: `Matrix.star_dotProduct_self_eq_ofReal_sum`) -/
theorem Matrix.star_dotProduct_self_eq_ofReal_sum (v : n → 𝕜) : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
  simp [dotProduct, RCLike.conj_mul]

/-- A nonzero vector has a multiple of length one. (crypto-notes: `Matrix.exists_smul_star_dotProduct_self_eq_one`) -/
theorem Matrix.exists_smul_star_dotProduct_self_eq_one {v : n → 𝕜} (hv : v ≠ 0) :
    ∃ c : 𝕜, star (c • v) ⬝ᵥ (c • v) = 1 := by
  have length_one (r : ℝ) (hr : 0 < r) (e : (r : 𝕜) = star v ⬝ᵥ v) :
      star ((((√r)⁻¹ : ℝ) : 𝕜) • v) ⬝ᵥ ((((√r)⁻¹ : ℝ) : 𝕜) • v) = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, ← e, RCLike.star_def, RCLike.conj_ofReal, smul_eq_mul, smul_eq_mul]
    norm_cast
    field_simp
    exact (Real.sq_sqrt hr.le).symm
  show ∃ c : 𝕜, star (c • v) ⬝ᵥ (c • v) = 1
  obtain ⟨r, hr, e⟩ := RCLike.pos_iff_exists_ofReal.1 (dotProduct_star_self_pos_iff.2 hv)
  exact ⟨_, length_one r hr e⟩

end

section

open _root_.Matrix
open scoped ComplexOrder
open RCLike (re)
variable {𝕜 n : Type*} [RCLike 𝕜]
variable [Fintype n] [DecidableEq n]

/-- (crypto-notes: `Matrix.re_dotProduct_smul_one_mulVec`) -/
theorem Matrix.re_dotProduct_smul_one_mulVec (c : ℝ) (v : n → 𝕜) :
    re (star v ⬝ᵥ (c • (1 : Matrix n n 𝕜)) *ᵥ v) = c * ∑ i, ‖v i‖ ^ 2 := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul, RCLike.smul_re, Matrix.star_dotProduct_self_eq_ofReal_sum, RCLike.ofReal_re]

end

end Paclib
