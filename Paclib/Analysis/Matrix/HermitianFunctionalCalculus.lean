/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Lagrange
import Paclib.Analysis.Matrix.Spectrum

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Analysis.Matrix.HermitianFunctionalCalculus`.
-/

namespace Paclib

section

open _root_.Matrix
open scoped ComplexOrder
open RCLike (re)
variable {𝕜 n : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} {f g : ℝ → ℝ}
variable [Fintype n] [DecidableEq n]

/-- (crypto-notes: `Matrix.IsHermitian.cfc_congr`) -/
theorem Matrix.IsHermitian.cfc_congr (hA : A.IsHermitian) (h : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    cfc f A = cfc g A := _root_.cfc_congr <| by rw [hA.spectrum_real_eq_range_eigenvalues]; rintro _ ⟨i, rfl⟩; exact h i

/-- `A` need not be Hermitian. (crypto-notes: `Matrix.IsHermitian.cfc_sub`) -/
theorem Matrix.cfc_sub (A : Matrix n n 𝕜) (f g : ℝ → ℝ) : cfc (fun x : ℝ => f x - g x) A = cfc f A - cfc g A :=
  _root_.cfc_sub (a := A) f g (hf := Matrix.continuousOn_spectrum A f) (hg := Matrix.continuousOn_spectrum A g)

/-- `A` need not be Hermitian. (crypto-notes: `Matrix.IsHermitian.cfc_mul`) -/
theorem Matrix.cfc_mul (A : Matrix n n 𝕜) (f g : ℝ → ℝ) : cfc (fun x : ℝ => f x * g x) A = cfc f A * cfc g A :=
  _root_.cfc_mul f g A (Matrix.continuousOn_spectrum A f) (Matrix.continuousOn_spectrum A g)

/-- `A` need not be Hermitian. (crypto-notes: `Matrix.IsHermitian.cfc_const_mul`) -/
theorem Matrix.cfc_const_mul (A : Matrix n n 𝕜) (c : ℝ) (f : ℝ → ℝ) : cfc (fun x : ℝ => c * f x) A = c • cfc f A :=
  _root_.cfc_const_mul c f A (Matrix.continuousOn_spectrum A f)

/-- (crypto-notes: `Matrix.IsHermitian.self_mul_cfc`) -/
theorem Matrix.IsHermitian.mul_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) : A * cfc f A = cfc (fun x : ℝ => x * f x) A :=
  ((Matrix.cfc_mul A (fun x => x) f).trans (congrArg (· * _) (cfc_id' ℝ A hA))).symm

/-- (crypto-notes: `Matrix.IsHermitian.cfc_mul_self`) -/
theorem Matrix.IsHermitian.cfc_mul_self (hA : A.IsHermitian) (f : ℝ → ℝ) : cfc f A * A = cfc (fun x : ℝ => f x * x) A :=
  ((Matrix.cfc_mul A f fun x => x).trans (congrArg (_ * ·) (cfc_id' ℝ A hA))).symm

/-- (crypto-notes: `Matrix.IsHermitian.trace_cfc`) -/
theorem Matrix.IsHermitian.trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) : (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : 𝕜) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle]; simp [trace]

/-- (crypto-notes: `Matrix.IsHermitian.re_trace_cfc`) -/
theorem Matrix.IsHermitian.re_trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) : re (cfc f A).trace = ∑ i, f (hA.eigenvalues i) := by
  simp [Matrix.IsHermitian.trace_cfc hA]

open Polynomial in
/-- Any real function of a Hermitian matrix is a polynomial in it, and the polynomial can be chosen to agree with the
function on any given finite set. -/
theorem Matrix.IsHermitian.exists_polynomial_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) {s : Set ℝ} (hs : s.Finite) :
    ∃ p : ℝ[X], (∀ x ∈ s, p.eval x = f x) ∧ cfc f A = aeval A p := by
  have h_eval_interpolate_toFinset (x) (hx : x ∈ s ∪ spectrum ℝ A) : (Lagrange.interpolate (hs.union A.finite_real_spectrum).toFinset id f).eval x = f x :=
    Lagrange.eval_interpolate_at_node (v := id) f Function.injective_id.injOn (by simpa using hx)
  show ∃ p : ℝ[X], (∀ x ∈ s, p.eval x = f x) ∧ cfc f A = aeval A p
  exact ⟨_, fun x hx => h_eval_interpolate_toFinset x (.inl hx), (_root_.cfc_congr fun x hx => (h_eval_interpolate_toFinset x (.inr hx)).symm).trans (cfc_polynomial _ A hA)⟩

/-- (crypto-notes: `Matrix.cfc_diagonal`) -/
theorem Matrix.cfc_diagonal_ofReal (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal fun i => (d i : 𝕜)) = diagonal fun i => (f (d i) : 𝕜) := by
  have h_aeval_diagonal_ofReal_apply (p : Polynomial ℝ) (hp : ∀ x ∈ Set.range d, p.eval x = f x) :
      Polynomial.aeval (diagonal fun i => (d i : 𝕜)) p = diagonal fun i => (f (d i) : 𝕜) := by
    rw [← diagonalAlgHom_apply ℝ, Polynomial.aeval_algHom_apply, diagonalAlgHom_apply]
    congr 1; ext i
    rw [← hp _ ⟨i, rfl⟩, ← RCLike.algebraMap_eq_ofReal, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    exact (Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : n => 𝕜) i) _ p).symm
  show cfc f (diagonal fun i => (d i : 𝕜)) = diagonal fun i => (f (d i) : 𝕜)
  obtain ⟨p, hp, h⟩ := Matrix.IsHermitian.exists_polynomial_cfc
    (isHermitian_diagonal_iff.2 fun i => RCLike.conj_ofReal (K := 𝕜) (d i)) f (Set.finite_range d)
  exact h.trans (h_aeval_diagonal_ofReal_apply p hp)

end

section

open _root_.Matrix
open scoped ComplexOrder
open RCLike (re)
variable {𝕜 m n : Type*} [RCLike 𝕜] {A B : Matrix n n 𝕜} {f : ℝ → ℝ}
variable [Fintype n] [DecidableEq n]
variable [Fintype m] [DecidableEq m]

/-- If `X` intertwines two Hermitian matrices, it intertwines every function of them. (crypto-notes:
`Matrix.IsHermitian.cfc_mul_eq_mul_cfc`, new proof) -/
theorem Matrix.IsHermitian.cfc_mul_eq_mul_cfc {B : Matrix m m 𝕜} (hB : B.IsHermitian) (hA : A.IsHermitian) {X : Matrix m n 𝕜}
    (h : B * X = X * A) (f : ℝ → ℝ) : cfc f B * X = X * cfc f A := by
  have h_pow_zero_mul : B ^ 0 * X = X * A ^ 0 := by
    simp
  have h_pow_add_one_mul (k : ℕ) (ih : B ^ k * X = X * A ^ k) : B ^ (k + 1) * X = X * A ^ (k + 1) := by
    rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have h_pow_mul (k : ℕ) : B ^ k * X = X * A ^ k := by
    induction k with
    | zero => exact h_pow_zero_mul
    | succ k ih => exact h_pow_add_one_mul k ih
  have h_aeval_monomial_mul (k : ℕ) (a : ℝ) :
      Polynomial.aeval B (Polynomial.monomial k a) * X = X * Polynomial.aeval A (Polynomial.monomial k a) := by
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, Matrix.smul_mul,
      Matrix.mul_smul, h_pow_mul]
  have h_aeval_add_mul {p q : Polynomial ℝ} (hp : Polynomial.aeval B p * X = X * Polynomial.aeval A p)
      (hq : Polynomial.aeval B q * X = X * Polynomial.aeval A q) :
      Polynomial.aeval B (p + q) * X = X * Polynomial.aeval A (p + q) := by
    rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  have h_aeval_mul (p : Polynomial ℝ) : Polynomial.aeval B p * X = X * Polynomial.aeval A p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact h_aeval_add_mul hp hq
    | monomial k a => exact h_aeval_monomial_mul k a
  have h_cfc_eq_aeval (p : Polynomial ℝ) (hp : ∀ x ∈ spectrum ℝ A, p.eval x = f x) : cfc f A = Polynomial.aeval A p :=
    (_root_.cfc_congr fun x hx => (hp x hx).symm).trans (cfc_polynomial p A hA)
  show cfc f B * X = X * cfc f A
  obtain ⟨p, hp, e⟩ := Matrix.IsHermitian.exists_polynomial_cfc hB f A.finite_real_spectrum
  rw [e, h_cfc_eq_aeval p hp, h_aeval_mul p]

/-- An isometry adds only zero eigenvalues. (crypto-notes: `Matrix.IsHermitian.cfc_isometry_conj`) -/
theorem Matrix.IsHermitian.cfc_mul_mul_conjTranspose {V : Matrix m n 𝕜} (hA : A.IsHermitian) (hV : Vᴴ * V = 1) (hf : f 0 = 0) :
    cfc f (V * A * Vᴴ) = V * cfc f A * Vᴴ := by
  have h_isHermitian_mul := isHermitian_mul_mul_conjTranspose V hA
  have h_eq_div_mul : f = fun x => f x / x * x := funext fun x => by by_cases hx : x = 0 <;> simp [hx, hf]
  show cfc f (V * A * Vᴴ) = V * cfc f A * Vᴴ
  rw [h_eq_div_mul, ← Matrix.IsHermitian.cfc_mul_self h_isHermitian_mul, ← Matrix.IsHermitian.cfc_mul_self hA]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.IsHermitian.cfc_mul_eq_mul_cfc h_isHermitian_mul hA (by rw [Matrix.mul_assoc, hV, Matrix.mul_one])]

/-- `X Xᴴ` and `Xᴴ X` have the same nonzero eigenvalues, with multiplicity. (crypto-notes:
`Matrix.sum_eigenvalues_mul_conjTranspose_comm`) -/
theorem Matrix.sum_eigenvalues_mul_conjTranspose_comm (X : Matrix m n 𝕜) (hf : f 0 = 0) :
    ∑ i, f ((isHermitian_mul_conjTranspose_self X).eigenvalues i) =
      ∑ j, f ((isHermitian_conjTranspose_mul_self X).eigenvalues j) := by
  have h_isHermitian_mul_conjTranspose := isHermitian_mul_conjTranspose_self X
  have h_isHermitian_conjTranspose_mul := isHermitian_conjTranspose_mul_self X
  have h_eq_mul_div : f = fun x => x * (f x / x) := funext fun x => by by_cases hx : x = 0 <;> simp [hx, hf, mul_div_cancel₀]
  show ∑ i, f (h_isHermitian_mul_conjTranspose.eigenvalues i) = ∑ j, f (h_isHermitian_conjTranspose_mul.eigenvalues j)
  rw [← Matrix.IsHermitian.re_trace_cfc h_isHermitian_mul_conjTranspose, ← Matrix.IsHermitian.re_trace_cfc h_isHermitian_conjTranspose_mul, h_eq_mul_div,
    ← Matrix.IsHermitian.mul_cfc h_isHermitian_mul_conjTranspose, ← Matrix.IsHermitian.mul_cfc h_isHermitian_conjTranspose_mul, Matrix.mul_assoc X, trace_mul_comm X,
    Matrix.mul_assoc, Matrix.IsHermitian.cfc_mul_eq_mul_cfc h_isHermitian_mul_conjTranspose h_isHermitian_conjTranspose_mul (Matrix.mul_assoc ..), ← Matrix.mul_assoc]

end

end Paclib
