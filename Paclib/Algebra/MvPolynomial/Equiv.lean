/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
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

end Paclib
