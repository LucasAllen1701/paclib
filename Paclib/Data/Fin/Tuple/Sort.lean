/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Fin.Tuple.Sort
import Paclib.Data.Finset.Sort
import Paclib.Data.Set.Finite.Range
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Fin.Tuple.Sort`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Equiv in
/-- At most one permutation puts a tuple in strictly decreasing order.
(Tau Ceti: `StrictAnti.perm_eq`) -/
theorem StrictAnti.perm_eq {n : ℕ} {α : Type*} [PartialOrder α] {f : Fin n → α} {τ₁ τ₂ : Perm (Fin n)}
    (h₁ : StrictAnti (f ∘ τ₁)) (h₂ : StrictAnti (f ∘ τ₂)) : τ₁ = τ₂ :=
  Equiv.ext <| congrFun <| ((τ₁.injective_comp f).mp h₁.injective).comp_left
    (Tuple.unique_antitone h₁.antitone h₂.antitone)

open _root_.Finset in
/-- A monotone tuple is determined by how often it takes each value.
(Tau Ceti: `Monotone.eq_of_card_filter_eq`) -/
theorem Monotone.eq_of_card_filter_eq {n : ℕ} {α : Type*} [PartialOrder α] [DecidableEq α] {f g : Fin n → α} (hf : Monotone f) (hg : Monotone g)
    (h : ∀ a, #{i | f i = a} = #{i | g i = a}) : f = g := by
  have hcount (a : α) (u : Fin n → α) : #{i | u i = a} = (List.ofFn u).count a := by
    simp
  show f = g
  refine List.ofFn_injective ((List.perm_iff_count.2 fun a => ?_).eq_of_sortedLE
    hf.sortedLE_ofFn hg.sortedLE_ofFn)
  rw [← hcount a, ← hcount a, h]

open _root_.Finset in
/-- An antitone tuple is determined by how often it takes each value.
(Tau Ceti: `Antitone.eq_of_card_filter_eq`) -/
theorem Antitone.eq_of_card_filter_eq {n : ℕ} {α : Type*} [PartialOrder α] [DecidableEq α] {f g : Fin n → α} (hf : Antitone f) (hg : Antitone g)
    (h : ∀ a, #{i | f i = a} = #{i | g i = a}) : f = g :=
  Monotone.eq_of_card_filter_eq (α := αᵒᵈ) hf hg h

open _root_.Tuple in
/-- An injective tuple becomes strictly monotone when it is sorted.
(Tau Ceti: `Tuple.strictMono_comp_sort`) -/
theorem Tuple.strictMono_comp_sort {β : Type*} [LinearOrder β] {m : ℕ} {b : Fin m → β} (hb : Function.Injective b) :
    StrictMono (b ∘ sort b) :=
  (monotone_sort b).strictMono_of_injective (hb.comp (sort b).injective)

open _root_.Tuple _root_.Finset in
/-- Two tuples of the same length and the same range, one of them injective, agree once they are sorted.
(Tau Ceti: `Tuple.comp_sort_eq_comp_sort_of_range_eq`) -/
theorem Tuple.comp_sort_eq_comp_sort_of_range_eq {β : Type*} [LinearOrder β] {m : ℕ} {b b' : Fin m → β} (hb : Function.Injective b)
    (h : Set.range b = Set.range b') : b ∘ sort b = b' ∘ sort b' := by
  have hb' : Function.Injective b' := Paclib.Function.Injective.of_range_eq hb h
  show b ∘ sort b = b' ∘ sort b'
  exact ((strictMono_comp_sort hb).range_inj_of_wellFoundedLT (strictMono_comp_sort hb')).1 <| by
    rw [(sort b).surjective.range_comp b, (sort b').surjective.range_comp b', h]

open _root_.Tuple _root_.Finset in
/-- Sorting an injective tuple lists its image in increasing order.
(Tau Ceti: `Tuple.comp_sort_eq_orderEmbOfFin`) -/
theorem Tuple.comp_sort_eq_orderEmbOfFin {β : Type*} [LinearOrder β] {m : ℕ} {b : Fin m → β} (hb : Function.Injective b) :
    b ∘ sort b = (univ.image b).orderEmbOfFin (by rw [card_image_of_injective _ hb, card_fin]) :=
  orderEmbOfFin_unique _ (fun _ => mem_image_of_mem _ (mem_univ _)) (strictMono_comp_sort hb)

open _root_.Tuple _root_.Finset in
/-- The place of `k` after sorting an injective tuple is the number of smaller entries.
(Tau Ceti: `Tuple.val_sort_symm_apply`) -/
theorem Tuple.val_sort_symm_apply {β : Type*} [LinearOrder β] {m : ℕ} {b : Fin m → β} (hb : Function.Injective b) (k : Fin m) :
    ((sort b).symm k : ℕ) = #{i | b i < b k} := by
  have h_card_image : #(univ.image b) = m := by
    rw [card_image_of_injective _ hb, card_fin]
  have h_orderEmbOfFin : (univ.image b).orderEmbOfFin h_card_image ((sort b).symm k) = b k := by
    rw [← comp_sort_eq_orderEmbOfFin hb, Function.comp_apply, Equiv.apply_symm_apply]
  have h_card_filter : #{x ∈ univ.image b | x < b k} = #{i | b i < b k} := by
    rw [filter_image, card_image_of_injective _ hb]
  show ((sort b).symm k : ℕ) = #{i | b i < b k}
  rw [← h_card_filter, ← h_orderEmbOfFin, Paclib.Finset.card_filter_lt_orderEmbOfFin]

end Paclib
