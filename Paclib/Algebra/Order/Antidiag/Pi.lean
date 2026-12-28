/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Order.Antidiag.Pi`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- A composition of `n` with parts in `s` vanishes off `s`.
(Tau Ceti: `Finset.eq_zero_of_notMem_of_mem_piAntidiag`) -/
theorem Finset.eq_zero_of_notMem_of_mem_piAntidiag {ι μ : Type*} [DecidableEq ι] [AddCommMonoid μ]
    [Finset.HasAntidiagonal μ] [DecidableEq μ] {s : Finset ι} {n : μ} {f : ι → μ} {i : ι}
    (hi : i ∉ s) (hf : f ∈ Finset.piAntidiag s n) : f i = 0 :=
  not_not.1 fun h => hi ((Finset.mem_piAntidiag.1 hf).2 i h)

open _root_.Finset in
/-- Vandermonde's identity for any number of factors.
(Tau Ceti: `Finset.sum_piAntidiag_prod_choose`) -/
theorem Finset.sum_piAntidiag_prod_choose {ι : Type*} [DecidableEq ι] (s : Finset ι) (K : ι → ℕ) (n : ℕ) :
    ∑ k ∈ s.piAntidiag n, ∏ i ∈ s, (K i).choose (k i) = (∑ i ∈ s, K i).choose n := by
  have h_empty (n : ℕ) : ∑ k ∈ (∅ : Finset ι).piAntidiag n, ∏ i ∈ ∅, (K i).choose (k i) = (∑ i ∈ ∅, K i).choose n := by
    cases n <;> simp
  have h_apply_eq_zero (a : ι) (s : Finset ι) (has : a ∉ s) (p : ℕ × ℕ) (g : ι → ℕ) (hg : g ∈ s.piAntidiag p.2) : g a = 0 :=
    eq_zero_of_notMem_of_mem_piAntidiag has hg
  have h_choose_apply (a : ι) (s : Finset ι) (has : a ∉ s) (p : ℕ × ℕ) (g : ι → ℕ) (hg : g ∈ s.piAntidiag p.2) :
      (K a).choose ((addRightEmbedding fun t => if t = a then p.1 else 0) g a) = (K a).choose p.1 := by
    simp [h_apply_eq_zero a s has p g hg]
  have h_ne (a : ι) (s : Finset ι) (has : a ∉ s) (i : ι) (hi : i ∈ s) : i ≠ a := ne_of_mem_of_not_mem hi has
  have h_prod (a : ι) (s : Finset ι) (has : a ∉ s) (p : ℕ × ℕ) (g : ι → ℕ) :
      ∏ x ∈ s, (K x).choose ((addRightEmbedding fun t => if t = a then p.1 else 0) g x) = ∏ i ∈ s, (K i).choose (g i) := by
    refine prod_congr rfl fun i hi => ?_
    simp [h_ne a s has i hi]
  have h_cons (a : ι) (s : Finset ι) (has : a ∉ s)
      (ih : ∀ (n : ℕ), ∑ k ∈ s.piAntidiag n, ∏ i ∈ s, (K i).choose (k i) = (∑ i ∈ s, K i).choose n) (n : ℕ) :
      ∑ k ∈ (cons a s has).piAntidiag n, ∏ i ∈ cons a s has, (K i).choose (k i) = (∑ i ∈ cons a s has, K i).choose n := by
    rw [piAntidiag_cons, sum_disjiUnion, sum_cons, Nat.add_choose_eq]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_map, ← ih, mul_sum]
    refine sum_congr rfl fun g hg => ?_
    rw [prod_cons]
    congr 1
    · exact h_choose_apply a s has p g hg
    · exact h_prod a s has p g
  show ∑ k ∈ s.piAntidiag n, ∏ i ∈ s, (K i).choose (k i) = (∑ i ∈ s, K i).choose n
  induction s using Finset.cons_induction generalizing n with
  | empty => exact h_empty n
  | cons a s has ih => exact h_cons a s has ih n

open _root_.Finset in
/-- Vandermonde's identity for any number of factors, with one part fixed.
(Tau Ceti: `Finset.sum_filter_piAntidiag_prod_choose`) -/
theorem Finset.sum_filter_piAntidiag_prod_choose {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s) (K : ι → ℕ)
    (n m : ℕ) :
    ∑ k ∈ s.piAntidiag n with k i = m, ∏ j ∈ s, (K j).choose (k j) =
      if m ≤ n then (K i).choose m * (∑ j ∈ s.erase i, K j).choose (n - m) else 0 := by
  have h_notMem : i ∉ s.erase i := notMem_erase i s
  have h_cons : (s.erase i).cons i h_notMem = s := by
    simp [hi]
  have h_apply_eq_zero (l : ℕ) (g : ι → ℕ) (hg : g ∈ (s.erase i).piAntidiag l) : g i = 0 :=
    eq_zero_of_notMem_of_mem_piAntidiag h_notMem hg
  have h_prod_erase (l : ℕ) (g : ι → ℕ) :
      ∏ j ∈ s.erase i, (K j).choose (g j + if j = i then l else 0) = ∏ j ∈ s.erase i, (K j).choose (g j) :=
    prod_congr rfl fun j hj => by rw [if_neg (mem_erase.1 hj).1, add_zero]
  have h_prod_cons (l : ℕ) (g : ι → ℕ) (hg : g i = 0) :
      ∏ j ∈ (s.erase i).cons i h_notMem, (K j).choose (g j + if j = i then l else 0) =
        (K i).choose l * ∏ j ∈ s.erase i, (K j).choose (g j) := by
    rw [prod_cons, h_prod_erase, hg, zero_add, if_pos rfl]
  have h_term (p : ℕ × ℕ) (g : ι → ℕ) (hg : g ∈ (s.erase i).piAntidiag p.2) :
      (if g i + p.1 = m then ∏ j ∈ (s.erase i).cons i h_notMem, (K j).choose (g j + if j = i then p.1 else 0) else 0) =
        if p.1 = m then (K i).choose p.1 * ∏ j ∈ s.erase i, (K j).choose (g j) else 0 := by
    rw [h_prod_cons p.1 g (h_apply_eq_zero p.2 g hg), h_apply_eq_zero p.2 g hg, zero_add]
  have h_sum (p : ℕ × ℕ) :
      ∑ g ∈ (s.erase i).piAntidiag p.2, (if p.1 = m then (K i).choose p.1 * ∏ j ∈ s.erase i, (K j).choose (g j) else 0) =
        if p.1 = m then (K i).choose p.1 * (∑ j ∈ s.erase i, K j).choose p.2 else 0 := by
    split_ifs <;> simp [← mul_sum, sum_piAntidiag_prod_choose]
  have h_eq_mk (p : ℕ × ℕ) (hp : p.1 + p.2 = n) (hpm : p.1 = m) : p = (m, n - m) :=
    Prod.ext hpm (by omega)
  have h_of_le (hmn : m ≤ n) :
      ∑ p ∈ antidiagonal n, (if p.1 = m then (K i).choose p.1 * (∑ j ∈ s.erase i, K j).choose p.2 else 0) =
        (K i).choose m * (∑ j ∈ s.erase i, K j).choose (n - m) := by
    rw [sum_eq_single_of_mem (m, n - m) (mem_antidiagonal.2 (Nat.add_sub_of_le hmn))
      fun p hp hne => if_neg fun hpm => hne (h_eq_mk p (mem_antidiagonal.1 hp) hpm), if_pos rfl]
  have h_ne (hmn : ¬m ≤ n) (p : ℕ × ℕ) (hp : p.1 + p.2 = n) : p.1 ≠ m := by
    omega
  have h_of_not_le (hmn : ¬m ≤ n) :
      ∑ p ∈ antidiagonal n, (if p.1 = m then (K i).choose p.1 * (∑ j ∈ s.erase i, K j).choose p.2 else 0) = 0 :=
    sum_eq_zero fun p hp => if_neg (h_ne hmn p (mem_antidiagonal.1 hp))
  show ∑ k ∈ s.piAntidiag n with k i = m, ∏ j ∈ s, (K j).choose (k j) =
      if m ≤ n then (K i).choose m * (∑ j ∈ s.erase i, K j).choose (n - m) else 0
  conv_lhs => rw [sum_filter, ← h_cons, piAntidiag_cons, sum_disjiUnion]
  simp only [sum_map, addRightEmbedding_apply, Pi.add_apply, ↓reduceIte]
  rw [sum_congr rfl fun p _ => (sum_congr rfl (h_term p)).trans (h_sum p)]
  split_ifs with hmn
  · exact h_of_le hmn
  · exact h_of_not_le hmn

end Paclib
