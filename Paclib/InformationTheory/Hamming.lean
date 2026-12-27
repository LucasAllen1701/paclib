/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.InformationTheory.Hamming

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.InformationTheory.Hamming`.
-/

namespace Paclib

open Finset
variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)]

/-- (crypto-notes: `hammingDist_eq_sum`) -/
theorem hammingDist_eq_sum (x y : ∀ i, β i) : hammingDist x y = ∑ i, if x i = y i then 0 else 1 := by
  simp only [hammingDist, card_filter, ne_eq, ite_not]

/-- Agreements and disagreements together make up all the positions. (crypto-notes: `card_agree_add_hammingDist`) -/
theorem card_filter_eq_univ_add_hammingDist (x y : ∀ i, β i) : #{i | x i = y i} + hammingDist x y = Fintype.card ι :=
  card_filter_add_card_filter_not _

/-- (crypto-notes: `hammingNorm_eq_sum`) -/
theorem hammingNorm_eq_sum [∀ i, Zero (β i)] (x : ∀ i, β i) : hammingNorm x = ∑ i, if x i = 0 then 0 else 1 :=
  hammingDist_eq_sum x 0

/-- Zero and nonzero entries together make up all the positions. (crypto-notes: `card_zero_add_hammingNorm`) -/
theorem card_filter_eq_zero_univ_add_hammingNorm [∀ i, Zero (β i)] (x : ∀ i, β i) : #{i | x i = 0} + hammingNorm x = Fintype.card ι :=
  card_filter_eq_univ_add_hammingDist x 0

/-- A word that vanishes outside `s` has weight at most `#s`. (crypto-notes: `hammingNorm_le_card`) -/
theorem hammingNorm_le_card [∀ i, Zero (β i)] {x : ∀ i, β i} {s : Finset ι} (h : ∀ i, i ∉ s → x i = 0) : hammingNorm x ≤ #s :=
  card_le_card fun i => by simpa using not_imp_comm.1 (h i)

/-- Renaming the positions does not change the weight. (crypto-notes: `hammingNorm_comp_equiv`) -/
theorem hammingNorm_comp_eq_hammingNorm {κ A : Type*} [Fintype κ] [DecidableEq A] [Zero A] (e : κ ≃ ι) (x : ι → A) :
    hammingNorm (x ∘ e) = hammingNorm x :=
  card_equiv e (by simp)

/-- (crypto-notes: `hammingDist_eq_hammingNorm_sub`) -/
theorem hammingDist_eq_hammingNorm_sub [∀ i, AddGroup (β i)] (x y : ∀ i, β i) : hammingDist x y = hammingNorm (x - y) := by
  simp [hammingNorm, hammingDist, sub_ne_zero]

/-- (crypto-notes: `Code.card_hammingNorm_eq`) -/
theorem card_filter_hammingNorm_eq_univ [DecidableEq ι] {A : Type*} [Fintype A] [DecidableEq A] [Zero A] (j : ℕ) :
    #{x : ι → A | hammingNorm x = j} = (Fintype.card ι).choose j * (Fintype.card A - 1) ^ j := by
  classical
  have mem_iff (S : Finset ι) (x : ι → A) (a : ι) : (x a ∈ if a ∈ S then ({0}ᶜ : Finset A) else {0}) ↔ (x a ≠ 0 ↔ a ∈ S) := by
    split_ifs with ha <;> simp [ha]
  have fiber (S : Finset ι) (hS : #S = j) : ({x ∈ {x : ι → A | hammingNorm x = j} | ({i | x i ≠ 0} : Finset ι) = S} : Finset _) =
      Fintype.piFinset fun i => if i ∈ S then ({0}ᶜ : Finset A) else {0} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff, hammingNorm, mem_iff]
    exact and_iff_right_of_imp fun h => (congrArg card (Finset.ext fun a => by simp [h])).trans hS
  have card_fiber (S : Finset ι) (hS : #S = j) :
      #(Fintype.piFinset fun i => if i ∈ S then ({0}ᶜ : Finset A) else {0}) = (Fintype.card A - 1) ^ j := by
    simp [apply_ite Finset.card, card_compl, hS]
  show #{x : ι → A | hammingNorm x = j} = (Fintype.card ι).choose j * (Fintype.card A - 1) ^ j
  rw [card_eq_sum_card_fiberwise (f := fun x : ι → A => ({i | x i ≠ 0} : Finset ι)) (t := powersetCard j univ)
    fun x hx => by simpa [hammingNorm] using hx, ← card_univ, ← card_powersetCard, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun S hS => (congrArg card (fiber S (mem_powersetCard.1 hS).2)).trans (card_fiber S (mem_powersetCard.1 hS).2)

end Paclib
