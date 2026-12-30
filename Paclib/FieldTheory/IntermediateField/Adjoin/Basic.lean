/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.FieldTheory.IntermediateField.Adjoin.Basic`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.IntermediateField _root_.Set in
/-- An element and its inverse generate the same field. (abc-lean:
`IntermediateField.adjoin_simple_inv`) -/
theorem IntermediateField.adjoin_simple_inv {k K : Type*} [Field k] [Field K] [Algebra k K]
    (f : K) :
    k⟮f⁻¹⟯ = k⟮f⟯ :=
  eq_of_forall_ge_iff fun F => by simp only [adjoin_simple_le_iff, inv_mem_iff]

open _root_.IntermediateField in
/-- Subtracting a constant does not change the field that an element generates. (abc-lean:
`IntermediateField.adjoin_simple_sub_algebraMap`) -/
theorem IntermediateField.adjoin_simple_sub_algebraMap {k K : Type*} [Field k] [Field K]
    [Algebra k K] (f : K) (a : k) :
    k⟮f - algebraMap k K a⟯ = k⟮f⟯ := by
  rw [sub_eq_add_neg, ← map_neg, adjoin_simple_add_algebraMap]

open _root_.IntermediateField _root_.Module in
/-- The degree over `k` of an element of a finite subextension `E` is at most `[E : k]`.
(abc-lean: `IntermediateField.natDegree_minpoly_le_finrank`) -/
theorem IntermediateField.natDegree_minpoly_le_finrank {k K : Type*} [Field k] [Field K]
    [Algebra k K] {E : IntermediateField k K} [FiniteDimensional k E] {a : K} (ha : a ∈ E) :
    (minpoly k a).natDegree ≤ finrank k E := by
  simpa only [minpoly_eq] using minpoly.natDegree_le (A := k) (⟨a, ha⟩ : E)

open _root_.IntermediateField _root_.Module in
/-- A compositum of `m` fields of degree at most `n` has degree at most `n ^ m`. An infinite
degree counts as `0`, and then the bound is empty. (abc-lean:
`IntermediateField.finrank_iSup_le_pow`) -/
theorem IntermediateField.finrank_iSup_le_pow {k K : Type*} [Field k] [Field K] [Algebra k K]
    {ι : Type*} [Fintype ι] {F : ι → IntermediateField k K} {n : ℕ}
    (degree : ∀ i, finrank k (F i) ≤ n) :
    finrank k ↥(⨆ i, F i) ≤ n ^ Fintype.card ι := by
  have h_cons (i : ι) (s : Finset ι) (hi : i ∉ s) (ih : finrank k ↥(s.sup fun i => F i) ≤ n ^ s.card) :
      finrank k ↥((Finset.cons i s hi).sup fun i => F i) ≤ n ^ (Finset.cons i s hi).card := by
    grw [Finset.sup_cons, Finset.card_cons, pow_succ', finrank_sup_le, ih, degree]
  show finrank k ↥(⨆ i, F i) ≤ n ^ Fintype.card ι
  rw [← Finset.sup_univ_eq_iSup, ← Finset.card_univ]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact IntermediateField.finrank_bot.le
  | cons i s hi ih => exact h_cons i s hi ih

open _root_.IntermediateField _root_.Set in
/-- Let `K = k(s)`. A ring homomorphism on `K` that maps `k` and `s` into a subfield maps all of
`K` into that subfield. (abc-lean: `IntermediateField.map_mem_of_adjoin_eq_top`) -/
theorem IntermediateField.map_mem_of_adjoin_eq_top {k K : Type*} [Field k] [Field K] [Algebra k K]
    {L : Type*} [DivisionRing L] {s : Set K} (top : adjoin k s = ⊤) (f : K →+* L) {S : Subfield L}
    (constants : ∀ c, f (algebraMap k K c) ∈ S) (generators : ∀ a ∈ s, f a ∈ S) (a : K) :
    f a ∈ S :=
  adjoin_le_subfield k s (K := S.comap f) (range_subset_iff.mpr constants) generators
    (top.ge mem_top)

open _root_.IntermediateField _root_.Set in
/-- Let `K = k(s)`. Two `k`-algebra homomorphisms from `K` that agree on `s` are equal.
(abc-lean: `IntermediateField.algHom_ext_of_adjoin_eq_top`) -/
theorem IntermediateField.algHom_ext_of_adjoin_eq_top {k K : Type*} [Field k] [Field K]
    [Algebra k K] {L : Type*} [Semiring L] [Algebra k L] {s : Set K} (top : adjoin k s = ⊤)
    {f g : K →ₐ[k] L} (agree : ∀ a ∈ s, f a = g a) :
    f = g :=
  AlgHom.ext <| map_mem_of_adjoin_eq_top top (.id K) (S := f.toRingHom.eqLocusField g) (by simp)
    agree

open _root_.IntermediateField _root_.Set in
/-- An element of `k(x)` is a quotient of polynomials in `x`, with a nonzero denominator.
(abc-lean: `IntermediateField.exists_aeval_ne_zero_eq_div`) -/
theorem IntermediateField.exists_aeval_ne_zero_eq_div {k K : Type*} [Field k] [Field K]
    [Algebra k K] {ι : Type*} {x : ι → K} {a : K} (ha : a ∈ adjoin k (range x)) :
    ∃ p q : MvPolynomial ι k, MvPolynomial.aeval x q ≠ 0 ∧ a = MvPolynomial.aeval x p / MvPolynomial.aeval x q := by
  have h_of_eq_zero (p q : MvPolynomial ι k) (eq : a = MvPolynomial.aeval x p / MvPolynomial.aeval x q)
      (zero : MvPolynomial.aeval x q = 0) :
      ∃ p q : MvPolynomial ι k, MvPolynomial.aeval x q ≠ 0 ∧ a = MvPolynomial.aeval x p / MvPolynomial.aeval x q :=
    ⟨0, 1, by simp, by simp [eq, zero]⟩
  have h_of_eq (p q : MvPolynomial ι k) (eq : a = MvPolynomial.aeval x p / MvPolynomial.aeval x q) :
      ∃ p q : MvPolynomial ι k, MvPolynomial.aeval x q ≠ 0 ∧ a = MvPolynomial.aeval x p / MvPolynomial.aeval x q := by
    obtain zero | ne := eq_or_ne (MvPolynomial.aeval x q) 0
    · exact h_of_eq_zero p q eq zero
    · exact ⟨p, q, ne, eq⟩
  show ∃ p q : MvPolynomial ι k, MvPolynomial.aeval x q ≠ 0 ∧ a = MvPolynomial.aeval x p / MvPolynomial.aeval x q
  obtain ⟨p, q, eq⟩ := (mem_adjoin_range_iff k x a).1 ha
  exact h_of_eq p q eq

end Paclib
