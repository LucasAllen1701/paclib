/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Data.Finset.Finsupp
import Mathlib.Algebra.MvPolynomial.Degrees
import Paclib.Data.Finsupp.Weight

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Algebra.MvPolynomial.Degrees`.

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.MvPolynomial
variable {σ ι R : Type*} [CommSemiring R] {p q : MvPolynomial σ R} {s : σ →₀ ℕ} {d e : ℕ} {i : σ}

/-- (crypto-notes: `MvPolynomial.sum_le_totalDegree`) -/
theorem MvPolynomial.sum_univ_le_totalDegree [Fintype σ] (h : s ∈ p.support) : ∑ i, s i ≤ p.totalDegree :=
  (s.sum_fintype (fun _ e => e) fun _ => rfl).symm.trans_le (le_totalDegree h)

/-- (crypto-notes: `MvPolynomial.totalDegree_X_le`) -/
theorem MvPolynomial.totalDegree_X_le (i : σ) : totalDegree (X i : MvPolynomial σ R) ≤ 1 :=
  (totalDegree_monomial_le ..).trans (by simp)

/-- (crypto-notes: `MvPolynomial.totalDegree_add_le`) -/
theorem MvPolynomial.totalDegree_add_le (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p + q).totalDegree ≤ d :=
  (totalDegree_add p q).trans (max_le hp hq)

/-- (crypto-notes: `MvPolynomial.totalDegree_mul_le`) -/
theorem MvPolynomial.totalDegree_mul_le_add (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ e) : (p * q).totalDegree ≤ d + e :=
  (totalDegree_mul p q).trans (add_le_add hp hq)

/-- (crypto-notes: `MvPolynomial.totalDegree_C_mul_le`) -/
theorem MvPolynomial.totalDegree_C_mul_le (a : R) (p : MvPolynomial σ R) : (C a * p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_mul (C a) p

/-- (crypto-notes: `MvPolynomial.totalDegree_le_sum_degreeOf`) -/
theorem MvPolynomial.totalDegree_le_sum_univ_degreeOf [Fintype σ] (p : MvPolynomial σ R) : p.totalDegree ≤ ∑ i, degreeOf i p :=
  Finset.sup_le fun s h => (s.sum_fintype (fun _ e => e) fun _ => rfl).trans_le (Finset.sum_le_sum fun i _ => monomial_le_degreeOf i h)

/-- (crypto-notes: `MvPolynomial.degreeOf_X_le`) -/
theorem MvPolynomial.degreeOf_X_le [DecidableEq σ] (i j : σ) : degreeOf i (X j : MvPolynomial σ R) ≤ if i = j then 1 else 0 := by
  have h_of_subsingleton [Subsingleton R] : degreeOf i (X j : MvPolynomial σ R) ≤ if i = j then 1 else 0 := by
    simp [Subsingleton.elim (X j : MvPolynomial σ R) 0]
  have h_of_nontrivial [Nontrivial R] : degreeOf i (X j : MvPolynomial σ R) ≤ if i = j then 1 else 0 := (degreeOf_X i j).le
  show degreeOf i (X j : MvPolynomial σ R) ≤ if i = j then 1 else 0
  rcases subsingleton_or_nontrivial R with _ | _
  · exact h_of_subsingleton
  · exact h_of_nontrivial

/-- (crypto-notes: `MvPolynomial.degreeOf_smul_le`) -/
theorem MvPolynomial.degreeOf_smul_le (i : σ) (a : R) (p : MvPolynomial σ R) : degreeOf i (a • p) ≤ degreeOf i p :=
  smul_eq_C_mul p a ▸ degreeOf_C_mul_le p i a

/-- (crypto-notes: `MvPolynomial.degreeOf_finsetSum_le`) -/
theorem MvPolynomial.degreeOf_sum_le_of_degreeOf_le {I : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ j ∈ I, degreeOf i (p j) ≤ d) :
    degreeOf i (∑ j ∈ I, p j) ≤ d := (degreeOf_sum_le i I p).trans (Finset.sup_le h)

open _root_.MvPolynomial in
/-- All exponents that occur in a polynomial of total degree at most `D` are at most `D`.
(abc-lean: `MvPolynomial.support_subset_finsupp_range`) -/
theorem MvPolynomial.support_subset_finsupp_range {R σ : Type*} [CommSemiring R] [Fintype σ]
    {p : MvPolynomial σ R} {D : ℕ} (hD : p.totalDegree ≤ D) :
    p.support ⊆ Finset.univ.finsupp fun _ => Finset.range (D + 1) :=
  fun _ ha => Finset.mem_finsupp_iff.2 ⟨Finset.subset_univ _, fun i _ =>
    Finset.mem_range_succ_iff.2 <|
      (p.monomial_le_degreeOf i ha).trans ((p.degreeOf_le_totalDegree i).trans hD)⟩

open _root_.MvPolynomial in
/-- A polynomial of degree at most `D` in `n` variables has at most `(D + 1) ^ n` monomials.
(abc-lean: `MvPolynomial.card_support_le_pow_of_totalDegree_le`) -/
theorem MvPolynomial.card_support_le_add_one_pow_card {R σ : Type*} [CommSemiring R]
    [Fintype σ] {p : MvPolynomial σ R} {D : ℕ} (hD : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ Fintype.card σ := by
  simpa using Finset.card_le_card (support_subset_finsupp_range hD)

open _root_.MvPolynomial in
/-- A change of the coefficients does not raise the total degree. (abc-lean:
`MvPolynomial.totalDegree_map_le`) -/
theorem MvPolynomial.totalDegree_map_le {R σ : Type*} [CommSemiring R] {S : Type*}
    [CommSemiring S] (φ : R →+* S) (p : MvPolynomial σ R) :
    (p.map φ).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

end Paclib
