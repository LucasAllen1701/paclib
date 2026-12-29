/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Algebra.Polynomial.Roots

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Algebra.Polynomial.Roots`.

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Polynomial Finset
variable {R : Type*}
variable [CommRing R] [IsDomain R] {p : R[X]}

/-- (crypto-notes: `Polynomial.card_le_natDegree_of_eval_eq_zero`) -/
theorem Polynomial.card_le_natDegree (hp : p ≠ 0) {Z : Finset R} (h : ∀ a ∈ Z, p.eval a = 0) : #Z ≤ p.natDegree :=
  card_le_degree_of_subset_roots fun a ha => (mem_roots hp).2 (h a ha)

/-- (crypto-notes: `Polynomial.sum_rootMultiplicity_le_natDegree`) -/
theorem Polynomial.sum_rootMultiplicity_le_natDegree (p : R[X]) (s : Finset R) : ∑ a ∈ s, rootMultiplicity a p ≤ p.natDegree := by
  classical
  simp only [← count_roots]
  exact (sum_le_sum_of_subset (subset_union_left (s₂ := p.roots.toFinset))).trans
    ((Multiset.sum_count_eq_card fun a ha => mem_union_right _ (Multiset.mem_toFinset.2 ha)).trans_le (card_roots' p))

/-- A polynomial that vanishes on a set is a multiple of the product of `X - a` over that set. (crypto-notes:
`Polynomial.prod_X_sub_C_dvd_of_eval_eq_zero`) -/
theorem Polynomial.prod_X_sub_C_dvd {s : Finset R} (h : ∀ a ∈ s, p.eval a = 0) : ∏ a ∈ s, (X - C a) ∣ p := by
  have h_prod_X_sub_C_dvd (hp : p = 0) : ∏ a ∈ s, (X - C a) ∣ p := by
    simp [hp]
  have h_of_ne_zero (hp : ¬p = 0) : ∏ a ∈ s, (X - C a) ∣ p :=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots hp s.val).2
      ((Multiset.le_iff_subset s.nodup).2 fun a ha => (mem_roots hp).2 (h a ha))
  show ∏ a ∈ s, (X - C a) ∣ p
  by_cases hp : p = 0
  · exact h_prod_X_sub_C_dvd hp
  · exact h_of_ne_zero hp

open _root_.Polynomial in
/-- If `π` divides the constant term of `c`, then `π ^ (m - l)` divides the coefficient of `X ^ l`
in every multiple of `c ^ m`. (abc-lean: `Polynomial.pow_sub_dvd_coeff`) -/
theorem Polynomial.pow_sub_dvd_coeff_pow_mul {A : Type*} [CommSemiring A] {π : A} {c : A[X]}
    (hc : π ∣ c.coeff 0) (g : A[X]) (m l : ℕ) :
    π ^ (m - l) ∣ (c ^ m * g).coeff l := by
  have factor : ∀ (o : Option (Fin m)) k,
      (o.elim g fun _ => c).coeff k ∈ Ideal.span {π} ^ ((o.elim 0 fun _ => 1) - k) := by
    rintro (_ | _) (_ | k) <;> simp [Ideal.mem_span_singleton, hc]
  show π ^ (m - l) ∣ (c ^ m * g).coeff l
  simpa [mul_comm, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
    coeff_prod_mem_ideal_pow_tsub .univ _ _ _ (fun o _ => factor o) l

open _root_.Polynomial in
/-- If a polynomial `p` over `F` is the product of the linear factors `X - a i` over `E`, its
roots in `E` are the `a i`. (abc-lean: `Polynomial.rootSet_eq_range_of_map_eq_prod`) -/
theorem Polynomial.rootSet_eq_range {F E ι : Type*} [CommRing F] [Field E]
    [Algebra F E] [Fintype ι] {p : F[X]} {a : ι → E}
    (factors : p.map (algebraMap F E) = ∏ i, (X - C (a i))) :
    p.rootSet E = .range a := by
  ext
  simp [mem_rootSet', ← eval_map_algebraMap, factors, eval_prod, Finset.prod_eq_zero_iff,
    sub_eq_zero, X_ne_C, eq_comm (a := a _)]

open _root_.Finset in
/-- In a field of characteristic zero, if the `x i` with `i ∈ T` are not all zero, then `∑ i ∈ T,
x i ^ m` is nonzero for some `m` with `1 ≤ m ≤ |T|`. (abc-lean: `Finset.exists_sum_pow_ne_zero`)
-/
theorem Finset.exists_sum_pow_ne_zero {ι K : Type*} [CommRing K] [IsDomain K] [CharZero K] {T : Finset ι}
    {x : ι → K} (ne : ∃ i ∈ T, x i ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ T.card ∧ ∑ i ∈ T, x i ^ m ≠ 0 := by
  classical
  let S := {j ∈ T | x j ≠ 0}
  let value := MvPolynomial.eval fun j : S => x j
  have power (sum_eq : ∀ (m : ℕ), 0 < m → m ≤ #T → ∑ i ∈ T, x i ^ m = 0) (m) (pos : 0 < m) (le : m ≤ S.card) :
      value (MvPolynomial.psum S K m) = 0 := by
    simpa [value, MvPolynomial.psum, sum_attach S (x · ^ m)] using
      (sum_filter_of_ne (by simp [pos.ne'])).trans (sum_eq m pos (le.trans (card_filter_le ..)))
  have exponent (a : ℕ × ℕ) (mem : a ∈ {a ∈ antidiagonal #S | a.1 < #S}) : a.1 + a.2 = S.card ∧ a.1 < S.card := by
    simpa using mem
  have h_term (sum_eq : ∀ (m : ℕ), 0 < m → m ≤ #T → ∑ i ∈ T, x i ^ m = 0) (a : ℕ × ℕ) (exponent : a.1 + a.2 = S.card ∧ a.1 < S.card) :
      value ((-1) ^ a.1 * MvPolynomial.esymm (↥S) K a.1 * MvPolynomial.psum (↥S) K a.2) = 0 := by
    simp [power sum_eq a.2 (by lia) (by lia)]
  have h_newton (sum_eq : ∀ (m : ℕ), 0 < m → m ≤ #T → ∑ i ∈ T, x i ^ m = 0) :
      value (S.card * MvPolynomial.esymm S K S.card) = 0 := by
    rw [MvPolynomial.mul_esymm_eq_sum, map_mul, map_sum, sum_eq_zero fun a mem => ?_, mul_zero]
    exact h_term sum_eq a (exponent a mem)
  have newton' (newton : value (S.card * MvPolynomial.esymm S K S.card) = 0) :
      (value : MvPolynomial (↥S) K →
        K) ((↑(#S.attach) : MvPolynomial (↥S) K) * ∑ t ∈ {S.attach}, ∏ i ∈ t, MvPolynomial.X i) = 0 := by
    rwa [MvPolynomial.esymm, univ_eq_attach, ← S.card_attach, powersetCard_self] at newton
  have h_forall_eq_zero (newton : value (S.card * MvPolynomial.esymm S K S.card) = 0) : ∀ i ∈ T, x i = 0 := by
    simpa [value, prod_eq_zero_iff, S, and_assoc] using newton' newton
  show ∃ m : ℕ, 0 < m ∧ m ≤ T.card ∧ ∑ i ∈ T, x i ^ m ≠ 0
  contrapose! ne with sum_eq
  exact h_forall_eq_zero (h_newton sum_eq)

end Paclib
