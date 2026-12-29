/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.MvPolynomial.Equiv`.

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 2 times in OpenAI VP ≠ VNP) -/
theorem MvPolynomial.finSuccEquiv_rename_succ {R : Type*} [CommSemiring R] {n : ℕ} (p : MvPolynomial (Fin n) R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  have h_finSuccEquiv_rename_succ_C : ∀ a, MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ (MvPolynomial.C a)) =
      Polynomial.C (MvPolynomial.C a) := fun a => by
    rw [MvPolynomial.rename_C,
      ← AlgEquiv.eq_symm_apply]; exact (RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C n) a).symm
  have h_finSuccEquiv_rename_succ_add (p q : MvPolynomial (Fin n) R)
      (hp : MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ p) = Polynomial.C p)
      (hq : MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ q) = Polynomial.C q) :
      MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ (p + q)) = Polynomial.C (p + q) := by
    simp [hp, hq]
  have h_finSuccEquiv_rename_succ_mul_X (p : MvPolynomial (Fin n) R) (i : Fin n)
      (hp : MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ p) = Polynomial.C p) :
      MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ (p * MvPolynomial.X i)) =
        Polynomial.C (p * MvPolynomial.X i) := by
    simp [hp, MvPolynomial.finSuccEquiv_X_succ]
  show MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ p) = Polynomial.C p
  induction p using MvPolynomial.induction_on with
  | C a => exact h_finSuccEquiv_rename_succ_C a
  | add p q hp hq => exact h_finSuccEquiv_rename_succ_add p q hp hq
  | mul_X p i hp => exact h_finSuccEquiv_rename_succ_mul_X p i hp

/-- (formal-conjectures: `eval_uniqueAlgEquiv_fin_one`) -/
theorem MvPolynomial.eval_uniqueAlgEquiv {R σ : Type*} [CommSemiring R] [Unique σ] (p : MvPolynomial σ R) (x : R) :
    (MvPolynomial.uniqueAlgEquiv R σ p).eval x = MvPolynomial.eval (fun _ => x) p := by
  have h_eval_uniqueAlgEquiv_C (a : R) :
      (MvPolynomial.uniqueAlgEquiv R σ (MvPolynomial.C a)).eval x =
        MvPolynomial.eval (fun _ => x) (MvPolynomial.C a : MvPolynomial σ R) := by
    simp
  have h_eval_uniqueAlgEquiv_add (p q : MvPolynomial σ R)
      (hp : (MvPolynomial.uniqueAlgEquiv R σ p).eval x = MvPolynomial.eval (fun _ => x) p)
      (hq : (MvPolynomial.uniqueAlgEquiv R σ q).eval x = MvPolynomial.eval (fun _ => x) q) :
      (MvPolynomial.uniqueAlgEquiv R σ (p + q)).eval x = MvPolynomial.eval (fun _ => x) (p + q) := by
    simp_all
  have h_eval_uniqueAlgEquiv_mul_X (p : MvPolynomial σ R) (i : σ)
      (hp : (MvPolynomial.uniqueAlgEquiv R σ p).eval x = MvPolynomial.eval (fun _ => x) p) :
      (MvPolynomial.uniqueAlgEquiv R σ (p * MvPolynomial.X i)).eval x = MvPolynomial.eval (fun _ => x) (p * MvPolynomial.X i) := by
    simp_all
  show (MvPolynomial.uniqueAlgEquiv R σ p).eval x = MvPolynomial.eval (fun _ => x) p
  induction p using MvPolynomial.induction_on with
  | C a => exact h_eval_uniqueAlgEquiv_C a
  | add p q hp hq => exact h_eval_uniqueAlgEquiv_add p q hp hq
  | mul_X p i hp => exact h_eval_uniqueAlgEquiv_mul_X p i hp

open _root_.Polynomial _root_.Polynomial.Bivariate in
open scoped _root_.Polynomial.Bivariate in
/-- The coefficient of `G` at the exponent `a`, as a polynomial in two variables, is its
coefficient of `X ^ a 0 * Y ^ a 1`. (abc-lean: `Polynomial.Bivariate.coeff_equivMvPolynomial`) -/
theorem Polynomial.Bivariate.coeff_equivMvPolynomial {R : Type*} [CommSemiring R] (G : R[X][Y])
    (a : Fin 2 →₀ ℕ) :
    (equivMvPolynomial R G).coeff a = (G.coeff (a 1)).coeff (a 0) := by
  have h_add (P Q : R[X][Y]) (hP : (equivMvPolynomial R P).coeff a = (P.coeff (a 1)).coeff (a 0))
      (hQ : (equivMvPolynomial R Q).coeff a = (Q.coeff (a 1)).coeff (a 0)) :
      (equivMvPolynomial R (P + Q)).coeff a = ((P + Q).coeff (a 1)).coeff (a 0) := by
    simp [hP, hQ]
  have h_monomial_add (j : ℕ) (P Q : R[X])
      (hP : (equivMvPolynomial R ((monomial j) P)).coeff a = (((monomial j) P).coeff (a 1)).coeff (a 0))
      (hQ : (equivMvPolynomial R ((monomial j) Q)).coeff a = (((monomial j) Q).coeff (a 1)).coeff (a 0)) :
      (equivMvPolynomial R ((monomial j) (P + Q))).coeff a = (((monomial j) (P + Q)).coeff (a 1)).coeff (a 0) := by
    simp [hP, hQ]
  have h_monomial_monomial (j i : ℕ) (r : R) :
      (equivMvPolynomial R ((monomial j) ((monomial i) r))).coeff a =
        (((monomial j) ((monomial i) r)).coeff (a 1)).coeff (a 0) := by
    rw [coeff_monomial, Finsupp.single_apply]
    split_ifs <;> simp [← C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, Finsupp.ext_iff, eq_comm, *]
  have h_monomial (j : ℕ) (p : R[X]) : (equivMvPolynomial R ((monomial j) p)).coeff a = (((monomial j) p).coeff (a 1)).coeff (a 0) := by
    induction p using Polynomial.induction_on' with
    | add P Q hP hQ => exact h_monomial_add j P Q hP hQ
    | monomial i r => exact h_monomial_monomial j i r
  show (equivMvPolynomial R G).coeff a = (G.coeff (a 1)).coeff (a 0)
  induction G using Polynomial.induction_on' with
  | add P Q hP hQ => exact h_add P Q hP hQ
  | monomial j p => exact h_monomial j p

open _root_.Polynomial _root_.Polynomial.Bivariate in
open scoped _root_.Polynomial.Bivariate in
/-- (abc-lean: `Polynomial.Bivariate.equivMvPolynomial_map`) -/
theorem Polynomial.Bivariate.equivMvPolynomial_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (G : R[X][Y]) :
    equivMvPolynomial S (G.map (mapRingHom φ)) = MvPolynomial.map φ (equivMvPolynomial R G) := by
  ext a
  simp [coeff_equivMvPolynomial, MvPolynomial.coeff_map]

open _root_.Polynomial _root_.Polynomial.Bivariate in
/-- Evaluation at `(x, y)` is the same in both rings, as `equivMvPolynomial` is evaluation at the
two variables. (abc-lean: `Polynomial.Bivariate.aeval_equivMvPolynomial`) -/
theorem Polynomial.Bivariate.aeval_equivMvPolynomial {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (x y : A) (G : R[X][Y]) :
    MvPolynomial.aeval ![x, y] (equivMvPolynomial R G) = aevalAeval x y G :=
  have same : (MvPolynomial.aeval ![x, y]).comp (equivMvPolynomial R) = aevalAeval x y := by
    ext <;> simp
  congr($same G)

open _root_.Polynomial _root_.Polynomial.Bivariate in
open scoped _root_.Polynomial.Bivariate in
/-- A bivariate polynomial has the same value at `(x, y)` in `MvPolynomial (Fin 2) R` and in
`R[X][Y]`. (abc-lean: `Polynomial.Bivariate.eval_equivMvPolynomial`) -/
theorem Polynomial.Bivariate.eval_equivMvPolynomial {R : Type*} [CommSemiring R] (x y : R)
    (G : R[X][Y]) :
    MvPolynomial.eval ![x, y] (equivMvPolynomial R G) = G.evalEval x y := by
  rw [← coe_aevalAeval_eq_evalEval, ← aeval_equivMvPolynomial, MvPolynomial.aeval_eq_eval]

open _root_.Polynomial _root_.Polynomial.Bivariate in
open scoped _root_.Polynomial.Bivariate in
/-- The degree in the variable `1` is the degree in `Y`. (abc-lean:
`Polynomial.Bivariate.degreeOf_one_equivMvPolynomial`) -/
theorem Polynomial.Bivariate.degreeOf_one_equivMvPolynomial {R : Type*} [CommSemiring R] (G : R[X][Y])
    :
    (equivMvPolynomial R G).degreeOf 1 = G.natDegree := by
  have h_coeff_apply (n : ℕ) : (∀ m ∈ ((equivMvPolynomial R) G).support, m 1 ≤ n) → ∀ (N : ℕ), n < N → G.coeff N = 0 := by
    intro le i lt
    ext j
    simpa [coeff_equivMvPolynomial, lt.not_ge] using le (.single 0 j + .single 1 i)
  have h_map_one_le (n : ℕ) : (∀ (N : ℕ), n < N → G.coeff N = 0) → ∀ m ∈ ((equivMvPolynomial R) G).support, m 1 ≤ n := by
    intro zero a mem
    by_contra! lt
    simp [coeff_equivMvPolynomial, zero _ lt] at mem
  show (equivMvPolynomial R G).degreeOf 1 = G.natDegree
  refine eq_of_forall_ge_iff fun n => ?_
  rw [MvPolynomial.degreeOf_le_iff, natDegree_le_iff_coeff_eq_zero]
  constructor
  · exact h_coeff_apply n
  · exact h_map_one_le n

open _root_.MvPolynomial in
/-- The value of `P` at `(x, y)` is the value of `P (X, y)` at `x`. (abc-lean:
`MvPolynomial.aeval_optionElim`) -/
theorem MvPolynomial.aeval_optionElim {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (P : MvPolynomial (Option σ) R) (x : S) (y : σ → S) :
    aeval (fun o => o.elim x y) P = ((optionEquivLeft R σ P).map (aeval y).toRingHom).eval x := by
  have h_C (r : R) :
      aeval (fun o => o.elim x y) (C r : MvPolynomial (Option σ) R) =
        ((optionEquivLeft R σ (C r)).map (aeval y).toRingHom).eval x := by
    simp
  have h_add (P Q : MvPolynomial (Option σ) R)
      (hP : aeval (fun o => o.elim x y) P = ((optionEquivLeft R σ P).map (aeval y).toRingHom).eval x)
      (hQ : aeval (fun o => o.elim x y) Q = ((optionEquivLeft R σ Q).map (aeval y).toRingHom).eval x) :
      aeval (fun o => o.elim x y) (P + Q) = ((optionEquivLeft R σ (P + Q)).map (aeval y).toRingHom).eval x := by
    simp [hP, hQ]
  have h_mul_X (P : MvPolynomial (Option σ) R) (o : Option σ)
      (hP : aeval (fun o => o.elim x y) P = ((optionEquivLeft R σ P).map (aeval y).toRingHom).eval x) :
      aeval (fun o => o.elim x y) (P * X o) = ((optionEquivLeft R σ (P * X o)).map (aeval y).toRingHom).eval x := by
    cases o <;> simp [hP]
  show aeval (fun o => o.elim x y) P = ((optionEquivLeft R σ P).map (aeval y).toRingHom).eval x
  induction P using MvPolynomial.induction_on with
  | C r => exact h_C r
  | add P Q hP hQ => exact h_add P Q hP hQ
  | mul_X P o hP => exact h_mul_X P o hP

open _root_.MvPolynomial in
/-- If `P` is regarded as a polynomial in the variable `none`, its derivative is the partial
derivative of `P` with respect to that variable. (abc-lean:
`MvPolynomial.optionEquivLeft_pderiv_none`) -/
theorem MvPolynomial.optionEquivLeft_pderiv_none {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial (Option σ) R) :
    optionEquivLeft R σ (pderiv none P) = (optionEquivLeft R σ P).derivative := by
  have h_C (r : R) : optionEquivLeft R σ (pderiv none (C r)) = (optionEquivLeft R σ (C r)).derivative := by
    simp
  have h_add (P Q : MvPolynomial (Option σ) R) (hP : optionEquivLeft R σ (pderiv none P) = (optionEquivLeft R σ P).derivative)
      (hQ : optionEquivLeft R σ (pderiv none Q) = (optionEquivLeft R σ Q).derivative) :
      optionEquivLeft R σ (pderiv none (P + Q)) = (optionEquivLeft R σ (P + Q)).derivative := by
    simp [hP, hQ]
  have h_mul_X (P : MvPolynomial (Option σ) R) (o : Option σ)
      (hP : optionEquivLeft R σ (pderiv none P) = (optionEquivLeft R σ P).derivative) :
      optionEquivLeft R σ (pderiv none (P * X o)) = (optionEquivLeft R σ (P * X o)).derivative := by
    cases o <;> simp [hP, mul_comm]
  show optionEquivLeft R σ (pderiv none P) = (optionEquivLeft R σ P).derivative
  induction P using MvPolynomial.induction_on with
  | C r => exact h_C r
  | add P Q hP hQ => exact h_add P Q hP hQ
  | mul_X P o hP => exact h_mul_X P o hP

end Paclib
