/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.MvPolynomial.Equiv`.
-/

namespace Paclib

/-- (A5: found 2 times in OpenAI VP ≠ VNP) -/
theorem MvPolynomial.finSuccEquiv_rename_succ {R : Type*} [CommSemiring R] {n : ℕ} (p : MvPolynomial (Fin n) R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  have h_finSuccEquiv_rename_succ_C : ∀ a, MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ (MvPolynomial.C a)) =
      Polynomial.C (MvPolynomial.C a) := fun a => by
    rw [MvPolynomial.rename_C,
      ← AlgEquiv.eq_symm_apply]; exact (RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C n) a).symm
  show MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ p) = Polynomial.C p
  induction p using MvPolynomial.induction_on with
  | C a => exact h_finSuccEquiv_rename_succ_C a
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.finSuccEquiv_X_succ]

end Paclib
