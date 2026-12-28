/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Instances.Matrix
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Instances.Matrix
import Mathlib.RingTheory.Complex
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Analysis.Calculus.FDeriv.Analytic`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.AnalyticAt in
/-- The derivative of an analytic function in a fixed direction is analytic. (abc-lean:
`AnalyticAt.fderiv_apply`) -/
theorem AnalyticAt.fderiv_apply {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {z : E} {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} [CompleteSpace F]
    (hf : AnalyticAt 𝕜 f z) (w : E) :
    AnalyticAt 𝕜 (fun y => _root_.fderiv 𝕜 f y w) z :=
  ((ContinuousLinearMap.apply 𝕜 F w).analyticAt _).comp hf.fderiv

open _root_.Matrix in
/-- The determinant of a matrix with analytic entries is analytic. (abc-lean:
`Matrix.analyticAt_det`) -/
theorem Matrix.analyticAt_det {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {z : E} {ι : Type*} [Fintype ι] {M : E → Matrix ι ι 𝕜}
    [DecidableEq ι] (hM : ∀ i j, AnalyticAt 𝕜 (fun y => M y i j) z) :
    AnalyticAt 𝕜 (fun y => (M y).det) z := by
  simp only [det_apply']
  fun_prop

/-- A matrix function that is continuous and invertible at `x` is invertible near `x`, and its
inverse is continuous at `x`. (abc-lean: `ContinuousAt.matrix_inv`) -/
theorem ContinuousAt.matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {X K : Type*}
    [TopologicalSpace X] [NormedField K] {A : X → Matrix ι ι K} {x} (hA : ContinuousAt A x)
    (ne : (A x).det ≠ 0) :
    (∀ᶠ y in nhds x, (A y).det ≠ 0) ∧ ContinuousAt (A ·)⁻¹ x :=
  ⟨(continuous_id.matrix_det.continuousAt.comp hA).eventually_ne ne,
    (continuousAt_matrix_inv _ (by simpa using continuousAt_inv₀ ne)).comp hA⟩

/-- (abc-lean: `Continuous.matrix_inv`) -/
theorem Continuous.matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {X K : Type*}
    [TopologicalSpace X] [NormedField K] {A : X → Matrix ι ι K} (hA : Continuous A)
    (det_ne : ∀ x, (A x).det ≠ 0) :
    Continuous fun x => (A x)⁻¹ :=
  continuous_iff_continuousAt.2 fun x => (Paclib.ContinuousAt.matrix_inv hA.continuousAt (det_ne x)).2

open _root_.ContinuousLinearMap _root_.Set _root_.Function in
open scoped _root_.ENNReal in
/-- The real determinant of a complex linear map is the square of the modulus of the complex one.
(abc-lean: `ContinuousLinearMap.det_restrictScalars_real`) -/
theorem ContinuousLinearMap.det_restrictScalars_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : E →L[ℂ] E) :
    (L.restrictScalars ℝ).det = ‖L.det‖ ^ 2 :=
  calc (L.restrictScalars ℝ).det = Algebra.norm ℝ L.det := LinearMap.det_restrictScalars
    _ = ‖L.det‖ ^ 2 := by rw [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

end Paclib
