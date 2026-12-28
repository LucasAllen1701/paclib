/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Data.Finsupp.Weight`.

## From the VP ≠ VNP and ETH projects

The lemmas marked "A5" generalize statements that repeat in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0. `docs/A5-library.md` says how they were chosen.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 3 times in Anthropic ETH) -/
theorem Finsupp.degree_sub_single_one_add_one {σ : Type*} {s : σ →₀ ℕ} {i : σ} (h : i ∈ s.support) :
    (s - Finsupp.single i 1).degree + 1 = s.degree := by
  have h_single_one_le : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h))
  have h2 : (s - Finsupp.single i 1 + Finsupp.single i 1).degree = s.degree := by rw [tsub_add_cancel_of_le h_single_one_le]
  show (s - Finsupp.single i 1).degree + 1 = s.degree
  simpa using h2

/-- A product of binomial coefficients vanishes unless all of its lower indices fit.
(Tau Ceti: `Finsupp.prod_choose_eq_zero`) -/
theorem Finsupp.prod_choose_eq_zero {σ : Type*} {d m : σ →₀ ℕ} (h : ¬d ≤ m) :
    (d.prod fun j k => (m j).choose k) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, m j < d j := by simpa [Finsupp.le_def] using h
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (by omega)) (Nat.choose_eq_zero_of_lt hj)

open _root_.Finsupp in
/-- A product of binomial coefficients is at most two to the power of the degree of the upper indices.
(Tau Ceti: `Finsupp.prod_choose_le_two_pow_degree`) -/
theorem Finsupp.prod_choose_le_two_pow_degree {σ : Type*} (d m : σ →₀ ℕ) :
    (d.prod fun j k => (m j).choose k) ≤ 2 ^ m.degree := by
  by_cases hdm : d ≤ m
  · calc (d.prod fun j k => (m j).choose k)
        ≤ ∏ j ∈ d.support, 2 ^ m j :=
          Finset.prod_le_prod fun j _ => Nat.choose_le_two_pow (m j) (d j)
      _ ≤ ∏ j ∈ m.support, 2 ^ m j :=
          Finset.prod_le_prod_of_subset_of_one_le (support_mono hdm)
            fun _ _ _ => Nat.one_le_two_pow
      _ = 2 ^ m.degree := by rw [Finset.prod_pow_eq_pow_sum, degree_apply]
  · rw [prod_choose_eq_zero hdm]
    exact Nat.zero_le _

open _root_.Finsupp in
/-- The size of the multiset of `d` is the degree of `d`.
(Tau Ceti: `Finsupp.card_toMultiset_eq_degree`) -/
theorem Finsupp.card_toMultiset_eq_degree {α : Type*} (d : α →₀ ℕ) :
    Multiset.card d.toMultiset = d.degree := by
  rw [card_toMultiset, degree_apply]
  rfl

open _root_.Finsupp in
/-- The weight of the counting function of a multiset.
(Tau Ceti: `Finsupp.weight_toFinsupp`) -/
theorem Finsupp.weight_toFinsupp {σ M : Type*} [DecidableEq σ] [AddCommMonoid M]
    (w : σ → M) (s : Multiset σ) :
    weight w s.toFinsupp = (s.map w).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, map_add, weight_single]
    simpa using congrArg (w i + ·) ih

open _root_.Finsupp in
/-- A product of powers of one element is its power by the degree.
(Tau Ceti: `Finsupp.prod_pow_eq_pow_degree`) -/
theorem Finsupp.prod_pow_eq_pow_degree {σ M : Type*} [CommMonoid M] (t : σ →₀ ℕ) (a : M) :
    (t.prod fun _ n => a ^ n) = a ^ t.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, degree_apply]

open _root_.Finsupp in
/-- The degree of `f.optionElim y`.
(Tau Ceti: `Finsupp.degree_optionElim`) -/
theorem Finsupp.degree_optionElim {σ R : Type*} [AddCommMonoid R] (f : σ →₀ R) (y : R) :
    (f.optionElim y).degree = y + f.degree := by
  have h (g : Option σ →₀ R) : g.degree = g.sum fun _ e => e := degree_apply g
  rw [h, sum_option_index _ _ (fun _ => rfl) fun _ _ _ => rfl, optionElim_apply_none,
    some_optionElim, degree_apply, Finsupp.sum]

open _root_.Finsupp in
/-- If all weights are at most `c`, the weight of `f` is at most its degree times `c`.
(Tau Ceti: `Finsupp.weight_le_degree_nsmul_of_mem_support`) -/
theorem Finsupp.weight_le_degree_nsmul {σ M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M] (f : σ →₀ ℕ) {w : σ → M} {c : M}
    (hw : ∀ s ∈ f.support, w s ≤ c) : weight w f ≤ degree f • c := by
  rw [weight_apply, degree_apply, Finsupp.sum, ← Finset.sum_nsmul_assoc]
  gcongr with s hs
  exact hw s hs

open _root_.Finsupp in
/-- The weight is linear in the weights: a scalar can be taken out.
(Tau Ceti: `Finsupp.weight_smul_left`) -/
theorem Finsupp.weight_smul_left {σ M : Type*} {R S : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [DistribSMul S M] [SMulCommClass R S M] (s : S) (c : σ → M) (w : σ →₀ R) :
    weight (s • c) w = s • weight c w := by
  simp only [weight_apply, smul_sum, Pi.smul_apply]
  exact sum_congr fun _ _ => smul_comm _ s _

open _root_.Finsupp in
/-- A weight that factors through an additive map `f` is `f` of a linear combination.
(Tau Ceti: `Finsupp.weight_comp_eq_apply_linearCombination`) -/
theorem Finsupp.weight_comp_eq_apply_linearCombination {σ M : Type*} {D : Type*} [AddCommMonoid M] [AddCommMonoid D]
    (f : M →+ D) (w : σ → M) (u : σ →₀ ℕ) :
    weight (f ∘ w) u = f (linearCombination ℕ w u) := by
  simp [weight_apply, linearCombination_apply, map_finsuppSum]

open _root_.Finsupp in
/-- The weight that counts the indices over `h` is the value of `Finsupp.mapDomain` at `h`.
(Tau Ceti: `Finsupp.weight_ite_eq_mapDomain_apply`) -/
theorem Finsupp.weight_ite_eq_mapDomain_apply {σ τ R : Type*} [DecidableEq τ] [Semiring R]
    (b : σ → τ) (e : σ →₀ R) (h : τ) :
    weight (fun j => if b j = h then (1 : R) else 0) e = e.mapDomain b h := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, mapDomain_add, Finsupp.add_apply]
  | single j n => by_cases hj : b j = h <;> simp [weight_single, mapDomain_single, hj]

end Paclib
