/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.RingTheory.MvPolynomial.Homogeneous`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.MvPolynomial _root_.MvPolynomial.IsHomogeneous in
/-- Dividing the arguments of a form of degree `d` by `t` divides its value by `t ^ d`. (abc-lean:
`MvPolynomial.IsHomogeneous.aeval_div`) -/
theorem MvPolynomial.IsHomogeneous.aeval_div {σ R : Type*} [CommSemiring R] {d : ℕ}
    {P : MvPolynomial σ R} {K : Type*} [Field K] [Algebra R K] (hP : P.IsHomogeneous d)
    (x : σ → K) (t : K) :
    MvPolynomial.aeval (fun i => x i / t) P = MvPolynomial.aeval x P / t ^ d := by
  have h_prod_div_pow (m) (hm : m ∈ P.support) : m.prod (fun i k => (x i / t) ^ k) = m.prod (fun i k => x i ^ k) / t ^ d := by
    simp [Finsupp.prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← hP (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum]
  show MvPolynomial.aeval (fun i => x i / t) P = MvPolynomial.aeval x P / t ^ d
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.sum_div]
  exact Finset.sum_congr rfl fun m hm => by rw [mul_div_assoc]; exact congrArg _ (h_prod_div_pow m hm)

open _root_.MvPolynomial in
/-- The module of forms of degree `e` in `n + 1` variables over a nonzero ring has rank `(e +
n).choose n`. (abc-lean: `MvPolynomial.finrank_homogeneousSubmodule`) -/
theorem MvPolynomial.finrank_homogeneousSubmodule {ι : Type*} [Fintype ι] {K : Type*} [CommRing K]
    [Nontrivial K] {n e : ℕ} (card_eq : Fintype.card ι = n + 1) :
    Module.finrank K (homogeneousSubmodule ι K e) = (e + n).choose n := by
  classical
  rw [homogeneousSubmodule_eq_finsupp_supported]
  calc _ = Nat.card {d : ι →₀ ℕ | d.degree = e} :=
        Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)
    _ = Nat.card (Sym ι e) := Nat.card_congr (Sym.equivNatSum ι e).symm
    _ = (n + e).choose e := by simp [Sym.card_sym_eq_choose, card_eq, add_right_comm n 1]
    _ = (e + n).choose n := by rw [add_comm, Nat.choose_symm_add]

open _root_.MvPolynomial _root_.Set in
/-- The top form of a nonzero polynomial is not zero. (abc-lean:
`MvPolynomial.homogeneousComponent_totalDegree_ne_zero`) -/
theorem MvPolynomial.homogeneousComponent_totalDegree_ne_zero {R ι : Type*} [CommSemiring R]
    {P : MvPolynomial ι R} (hP : P ≠ 0) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  have ex : ∃ m ∈ P.support, P.totalDegree = m.degree := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hP) _
  show homogeneousComponent P.totalDegree P ≠ 0
  obtain ⟨m, hm, top⟩ := ex
  exact ne_zero_iff.mpr ⟨m, by simpa [coeff_homogeneousComponent, top] using hm⟩

open _root_.MvPolynomial in
/-- (abc-lean: `MvPolynomial.map_homogeneousComponent`) -/
theorem MvPolynomial.map_homogeneousComponent {R A ι : Type*} [CommSemiring R] [CommSemiring A] (φ : R →+* A) (d : ℕ) (P : MvPolynomial ι R) :
    (homogeneousComponent d P).map φ = homogeneousComponent d (P.map φ) := by
  simp [MvPolynomial.ext_iff, coeff_map, coeff_homogeneousComponent, apply_ite φ]

open _root_.MvPolynomial _root_.MvPolynomial.IsWeightedHomogeneous in
/-- A polynomial whose monomials all occur in a weighted homogeneous one is weighted homogeneous
of the same degree. (abc-lean: `MvPolynomial.IsWeightedHomogeneous.of_support_subset`) -/
theorem MvPolynomial.IsWeightedHomogeneous.of_support_subset {σ R S : Type*} [CommSemiring R]
    [CommSemiring S] {w : σ → ℕ} {d : ℕ} {f : MvPolynomial σ R} {g : MvPolynomial σ S}
    (hf : f.IsWeightedHomogeneous w d) (subset : g.support ⊆ f.support) :
    g.IsWeightedHomogeneous w d :=
  fun _ ne => hf (mem_support_iff.1 (subset (mem_support_iff.2 ne)))

open _root_.MvPolynomial in
/-- A weighted homogeneous polynomial stays so, of the same degree, under a renaming of the
variables that preserves their weights. (abc-lean: `MvPolynomial.IsWeightedHomogeneous.rename`) -/
theorem MvPolynomial.IsWeightedHomogeneous.rename {σ τ R : Type*} [CommSemiring R] {w : τ → ℕ}
    {e : σ → τ} {P : MvPolynomial σ R} {d} (hP : P.IsWeightedHomogeneous (w ∘ e) d) :
    (rename e P).IsWeightedHomogeneous w d := fun m ne => by
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ ne
  exact (Finsupp.linearCombination_mapDomain ..).trans (hP hu)

/-- A form stays a form if all weights are multiplied by a constant. (abc-lean:
`MvPolynomial.IsWeightedHomogeneous.smul_const`) -/
theorem MvPolynomial.IsWeightedHomogeneous.smul_const {σ R M : Type*} [CommSemiring R]
    [AddCommMonoid M] {w : σ → ℕ} {e} {f : MvPolynomial σ R} (hf : f.IsWeightedHomogeneous w e)
    (a : M) :
    f.IsWeightedHomogeneous (w · • a) (e • a) :=
  fun _ ne => by simp [← hf ne, Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, mul_smul]

end Paclib
