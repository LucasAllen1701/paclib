/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Paclib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Analysis.Normed.Algebra.MatrixExponential`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.NormedSpace _root_.Finset in
open scoped _root_.Nat in
/-- If `A ^ m = 0`, then `exp A` is the sum of the first `m` terms of its series. (abc-lean:
`NormedSpace.exp_eq_sum_of_pow_eq_zero`) -/
theorem NormedSpace.exp_of_pow_eq_zero (𝕜 : Type*) {𝔸 : Type*} [Field 𝕜] [CharZero 𝕜]
    [Ring 𝔸] [Algebra 𝕜 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] {A : 𝔸} {m : ℕ}
    (zero : A ^ m = 0) :
    exp A = ∑ k ∈ range m, (k ! : 𝕜)⁻¹ • A ^ k := by
  rw [exp_eq_tsum 𝕜]
  exact tsum_eq_sum fun k hk => by rw [pow_eq_zero_of_le (by simpa using hk) zero, smul_zero]

open _root_.NormedSpace in
open scoped _root_.Nat in
/-- If `exp A` is a unit, then the exponential series of `A` converges to it. (A divergent series
has the sum zero by convention.) (abc-lean: `NormedSpace.hasSum_exp_of_isUnit`) -/
theorem NormedSpace.hasSum_exp_of_isUnit (𝕜 : Type*) {𝔸 : Type*} [Field 𝕜] [CharZero 𝕜] [Ring 𝔸]
    [Algebra 𝕜 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] {A : 𝔸} (unit : IsUnit (exp A)) :
    HasSum (fun k : ℕ => (k ! : 𝕜)⁻¹ • A ^ k) (exp A) := by
  have unit' : IsUnit ((fun x => ∑' (n : ℕ), (↑n ! : 𝕜)⁻¹ • x ^ n) A) := by
    rwa [exp_eq_tsum 𝕜] at unit
  show HasSum (fun k : ℕ => (k ! : 𝕜)⁻¹ • A ^ k) (exp A)
  rw [exp_eq_tsum 𝕜]
  nontriviality 𝔸 using Subsingleton.eq_zero (α := 𝔸)
  exact Summable.hasSum (by_contra fun diverges =>
    unit'.ne_zero (tsum_eq_zero_of_not_summable diverges))

open _root_.Matrix _root_.NormedSpace _root_.Finset in
open scoped _root_.Nat in
/-- If `X A = B X` for real or complex matrices, then `X exp A = exp B X`. (abc-lean:
`Matrix.mul_exp_eq_exp_mul`) -/
theorem Matrix.mul_exp_eq_exp_mul {𝕜 ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [RCLike 𝕜] {A : Matrix ι ι 𝕜} {B : Matrix κ κ 𝕜} {X : Matrix κ ι 𝕜}
    (intertwines : X * A = B * X) :
    X * exp A = exp B * X := by
  have left := (NormedSpace.hasSum_exp_of_isUnit 𝕜 (isUnit_exp A)).map (addMonoidHomMulLeft X)
    (continuous_const.matrix_mul continuous_id)
  have right := (NormedSpace.hasSum_exp_of_isUnit 𝕜 (isUnit_exp B)).map (addMonoidHomMulRight X)
    (continuous_id.matrix_mul continuous_const)
  show X * exp A = exp B * X
  exact left.unique
    (right.congr_fun fun k => by simp [pow_mul_eq_mul_pow_of_mul_eq_mul intertwines.symm])

open _root_.Matrix _root_.NormedSpace in
open scoped _root_.Nat in
/-- If `exp A` is a unit, then the series `∑ Aᵏ v / k!` converges to `exp A *ᵥ v`. (abc-lean:
`Matrix.hasSum_exp_mulVec`) -/
theorem Matrix.hasSum_exp_mulVec {𝕜 ι : Type*} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField 𝕜] [CharZero 𝕜] {A : Matrix ι ι 𝕜} (unit : IsUnit (exp A)) (v : ι → 𝕜) :
    HasSum (fun k : ℕ => (k ! : 𝕜)⁻¹ • A ^ k *ᵥ v) (exp A *ᵥ v) := by
  simpa [mulVec.addMonoidHomLeft, Function.comp_def, smul_mulVec] using
    (NormedSpace.hasSum_exp_of_isUnit 𝕜 unit).map (mulVec.addMonoidHomLeft v)
      (continuous_id.matrix_mulVec continuous_const)

open _root_.Matrix _root_.NormedSpace _root_.Finset in
open scoped _root_.Nat in
/-- An eigenvector of `A` with eigenvalue `c` is one of `exp A` with eigenvalue `exp c`, if both
series converge. (abc-lean: `Matrix.exp_mulVec_eq_smul_of_isUnit`) -/
theorem Matrix.exp_mulVec_eq_smul_of_isUnit {𝕜 ι : Type*} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField 𝕜] [CharZero 𝕜] {A : Matrix ι ι 𝕜} {v : ι → 𝕜} {c : 𝕜}
    (unit : IsUnit (exp A)) (unit' : IsUnit (exp c)) (eigen : A *ᵥ v = c • v) :
    exp A *ᵥ v = exp c • v := by
  have powers (k : ℕ) : A ^ k *ᵥ v = c ^ k • v := by
    simpa using aeval_mulVec_eq_eval_smul eigen (.X ^ k)
  show exp A *ᵥ v = exp c • v
  refine (hasSum_exp_mulVec unit v).unique ?_
  simpa [powers, smul_smul] using (NormedSpace.hasSum_exp_of_isUnit 𝕜 unit').smul_const v

open _root_.Matrix _root_.NormedSpace _root_.Finset in
open scoped _root_.Nat in
/-- An eigenvector of `A` with eigenvalue `c` is one of `exp A` with eigenvalue `exp c`.
(abc-lean: `Matrix.exp_mulVec_eq_smul`) -/
theorem Matrix.exp_mulVec_eq_smul {𝕜 ι : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} {v : ι → 𝕜} {c : 𝕜} (eigen : A *ᵥ v = c • v) :
    exp A *ᵥ v = exp c • v :=
  exp_mulVec_eq_smul_of_isUnit (isUnit_exp A) (NormedSpace.isUnit_exp c) eigen

end Paclib
