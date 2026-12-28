/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.LinearAlgebra.Determinant`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.AlternatingMap _root_.Set _root_.Matrix _root_.Module in
/-- An alternating map of top degree is the determinant times its value on a basis. (abc-lean:
`AlternatingMap.apply_eq_det_smul`) -/
theorem AlternatingMap.eq_det_smul {R M N ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι] (f : M [⋀^ι]→ₗ[R] N)
    (e : Basis ι R M) (θ : ι → M) :
    f θ = e.det θ • f e := by
  suffices f = e.det.smulRight (f e) from congr($this θ)
  refine e.ext_alternating fun i hi => ?_
  lift i to Equiv.Perm ι using hi.bijective_of_finite
  simp [← Function.comp_def e i, map_perm, e.det_self]

/-- If the arguments `v` of an alternating map are replaced by their linear combinations with the
square matrix of coefficients `A`, the value is multiplied by `det A`. (abc-lean:
`AlternatingMap.map_sum_smul_eq_det_smul`) -/
theorem AlternatingMap.map_sum_smul_eq_det_smul {R M N ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι] (f : M [⋀^ι]→ₗ[R] N)
    (A : Matrix ι ι R) (v : ι → M) :
    f (fun i => ∑ j, A i j • v j) = A.det • f v := by
  simpa [Pi.basisFun_det] using!
    Paclib.AlternatingMap.eq_det_smul (f.compLinearMap (Fintype.linearCombination R v)) (Pi.basisFun R ι) A

open _root_.Module _root_.Module.Basis _root_.Set _root_.Submodule in
/-- **Cramer's rule.** The vector `x` times the determinant of a family `θ` is the combination of
the `θ l` whose coefficients are the determinants of `θ` with `θ l` replaced by `x`. (abc-lean:
`Module.Basis.det_smul_eq_sum`) -/
theorem Module.Basis.det_smul_eq_sum {V ι : Type*} [AddCommGroup V] [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] [Module R V] (e : Basis ι R V) (θ : ι → V) (x : V) :
    e.det θ • x = ∑ l, e.det (Function.update θ l x) • θ l := by
  refine e.ext_elem fun i => ?_
  simpa [det_apply, toMatrix_update, Matrix.mulVec, dotProduct, Matrix.cramer_apply, toMatrix_apply,
    mul_comm] using congrFun ((e.toMatrix θ).mulVec_cramer (e.repr x)).symm i

open _root_.Module in
/-- Replacing the member `b i` of a basis by `x` multiplies the determinant by the `i`-th
coordinate of `x` in this basis. This is the `i`-th coordinate of Cramer's rule. (abc-lean:
`Module.Basis.det_update`) -/
theorem Module.Basis.det_update {V ι : Type*} [AddCommGroup V] [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] [Module R V] (e : Basis ι R V) (b : Basis ι R V) (i : ι) (x : V) :
    e.det (Function.update b i x) = e.det b * b.repr x i := by
  simpa [Finsupp.single_apply] using congr(b.repr $(Paclib.Module.Basis.det_smul_eq_sum e b x) i).symm

open _root_.Module in
/-- A family whose determinant relative to a basis is a unit is itself a basis. (abc-lean:
`Module.Basis.exists_coe_eq`) -/
theorem Module.Basis.exists_coe_eq {V ι : Type*} [AddCommGroup V] [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] [Module R V] (e : Basis ι R V) {x : ι → V} (unit : IsUnit (e.det x))
    :
    ∃ b : Basis ι R V, ⇑b = x :=
  have ⟨independent, spans⟩ := e.is_basis_iff_det.2 unit
  ⟨.mk independent spans.ge, Basis.coe_mk ..⟩

end Paclib
