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
  induction s using Finset.cons_induction generalizing n with
  | empty => cases n <;> simp
  | cons a s has ih =>
    rw [piAntidiag_cons, sum_disjiUnion, sum_cons, Nat.add_choose_eq]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_map, ← ih, mul_sum]
    refine sum_congr rfl fun g hg => ?_
    have hga := eq_zero_of_notMem_of_mem_piAntidiag has hg
    rw [prod_cons]
    congr 1
    · simp [hga]
    · refine prod_congr rfl fun i hi => ?_
      have hia : i ≠ a := ne_of_mem_of_not_mem hi has
      simp [hia]

open _root_.Finset in
/-- Vandermonde's identity for any number of factors, with one part fixed.
(Tau Ceti: `Finset.sum_filter_piAntidiag_prod_choose`) -/
theorem Finset.sum_filter_piAntidiag_prod_choose {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s) (K : ι → ℕ)
    (n m : ℕ) :
    ∑ k ∈ s.piAntidiag n with k i = m, ∏ j ∈ s, (K j).choose (k j) =
      if m ≤ n then (K i).choose m * (∑ j ∈ s.erase i, K j).choose (n - m) else 0 := by
  have hi' : i ∉ s.erase i := notMem_erase i s
  have hs : (s.erase i).cons i hi' = s := by simp [hi]
  conv_lhs => rw [sum_filter, ← hs, piAntidiag_cons, sum_disjiUnion]
  simp only [sum_map, addRightEmbedding_apply, Pi.add_apply, ↓reduceIte]
  have hterm : ∀ p ∈ antidiagonal n, ∀ g ∈ (s.erase i).piAntidiag p.2,
      (if g i + p.1 = m then ∏ j ∈ (s.erase i).cons i hi',
          (K j).choose (g j + if j = i then p.1 else 0) else 0) =
        if p.1 = m then (K i).choose m * ∏ j ∈ s.erase i, (K j).choose (g j) else 0 := by
    intro p _ g hg
    have hgi := eq_zero_of_notMem_of_mem_piAntidiag hi' hg
    rw [hgi, zero_add]
    split_ifs with hp
    · rw [prod_cons]
      congr 1
      · simp [hgi, hp]
      · refine prod_congr rfl fun j hj => ?_
        simp [(mem_erase.mp hj).1]
    · rfl
  rw [sum_congr rfl fun p hp => sum_congr rfl (hterm p hp)]
  split_ifs with hmn
  · rw [sum_eq_single (m, n - m)]
    · simp [← mul_sum, sum_piAntidiag_prod_choose]
    · rintro ⟨a, b⟩ hab hne
      have ha : a ≠ m := fun ham => hne (by
        rw [HasAntidiagonal.mem_antidiagonal] at hab
        ext <;> simp <;> omega)
      simp [ha]
    · intro h
      exact absurd (by simp [HasAntidiagonal.mem_antidiagonal, Nat.add_sub_of_le hmn]) h
  · refine sum_eq_zero fun p hp => ?_
    have ha : p.1 ≠ m := by
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      omega
    simp [ha]

end Paclib
