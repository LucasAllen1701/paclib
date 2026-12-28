/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2026 Samuel Schlesinger.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Set.Function
import Mathlib.Data.Finset.Max
import Std.Data.TreeSet.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finset.Card`

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset in
/-- If an involution of `s` maps a point without `p` to one with `p`, then at most half of the points are without `p`.
(CSLib: `card_filter_not_le_card_filter_of_involution`) -/
theorem Finset.card_filter_not_le_card_filter {α : Type*} {s : Finset α} {f : α → α} {p : α → Prop} [DecidablePred p]
    (hf : ∀ x ∈ s, f (f x) = x) (hfs : ∀ x ∈ s, f x ∈ s) (hp : ∀ x ∈ s, p x ∨ p (f x)) :
    #{x ∈ s | ¬p x} ≤ #{x ∈ s | p x} := by
  have h_mapsTo : Set.MapsTo f {x ∈ s | ¬p x} {x ∈ s | p x} := by grind [Set.MapsTo]
  have h_injOn : Set.InjOn f {x ∈ s | ¬p x} := by grind [Set.InjOn]
  show #{x ∈ s | ¬p x} ≤ #{x ∈ s | p x}
  exact card_le_card_of_injOn f (by simpa using h_mapsTo) (by simpa using h_injOn)

open _root_.Finset in
/-- (CSLib: `card_div_two_le_card_filter_of_involution`) -/
theorem Finset.card_le_two_mul_card_filter {α : Type*} {s : Finset α} {f : α → α} {p : α → Prop} [DecidablePred p]
    (hf : ∀ x ∈ s, f (f x) = x) (hfs : ∀ x ∈ s, f x ∈ s) (hp : ∀ x ∈ s, p x ∨ p (f x)) : #s ≤ 2 * #{x ∈ s | p x} := by
  have h_card_filter_not_le := Finset.card_filter_not_le_card_filter hf hfs hp
  have h_card_filter_add : #{x ∈ s | p x} + #{x ∈ s | ¬p x} = #s := card_filter_add_card_filter_not p
  show #s ≤ 2 * #{x ∈ s | p x}
  omega

/-- (formal-conjectures: `card_to_finset_eq_tree_set_size`) -/
theorem List.size_ofList_eq_card_toFinset {α : Type*} [DecidableEq α] (l : List α) (cmp : α → α → Ordering) [Std.TransCmp cmp]
    [Std.LawfulEqCmp cmp] : (Std.TreeSet.ofList l cmp).size = l.toFinset.card := by
  have h_toFinset_eq : l.toFinset = (Std.TreeSet.ofList l cmp).toList.toFinset := by ext; simp
  have h_nodup : (Std.TreeSet.ofList l cmp).toList.Nodup :=
    (Std.TreeSet.distinct_toList (t := .ofList l cmp)).imp fun {_ _} h h_eq => h (by rw [h_eq]; exact Std.ReflCmp.compare_self)
  show (Std.TreeSet.ofList l cmp).size = l.toFinset.card
  rw [h_toFinset_eq, List.toFinset_card_of_nodup h_nodup, Std.TreeSet.length_toList]

open _root_.Finset in
/-- (Tau Ceti: `Finset.card_filter_lt_add_card_filter_gt_add_one`) -/
theorem Finset.card_filter_lt_add_card_filter_gt {α : Type*} [LinearOrder α] {s : Finset α} {t : α}
    (ht : t ∈ s) : #{x ∈ s | x < t} + #{x ∈ s | t < x} + 1 = #s := by
  have h_filter_lt : {x ∈ s | x < t} = {x ∈ s.erase t | x < t} := by
    ext x
    simp only [mem_filter, mem_erase]
    grind
  have h_filter_lt_eq : {x ∈ s | t < x} = {x ∈ s.erase t | ¬ x < t} := by
    ext x
    simp only [mem_filter, mem_erase]
    grind
  show #{x ∈ s | x < t} + #{x ∈ s | t < x} + 1 = #s
  rw [← card_erase_add_one ht,
    ← card_filter_add_card_filter_not (s := s.erase t) (p := fun x => x < t)]
  rw [h_filter_lt, h_filter_lt_eq]

open _root_.Finset in
/-- (Tau Ceti: `Finset.filter_min'_lt_eq_erase`) -/
theorem Finset.filter_min'_lt {α : Type*} [LinearOrder α] {s : Finset α} (hs : s.Nonempty) :
    {x ∈ s | s.min' hs < x} = s.erase (s.min' hs) :=
  (filter_congr fun y hy => ⟨LT.lt.ne', (s.min'_le y hy).lt_of_ne'⟩).trans (filter_ne' s _)

open _root_.Finset in
/-- (Tau Ceti: `Finset.injOn_insert_erase`) -/
theorem Finset.coe_insert_erase_injOn {α β : Type*} [DecidableEq α] {f : α → β} {s : Finset α} {a b : α}
    (hs : Set.InjOn f s) (ha : a ∈ s) (hab : f a = f b) :
    Set.InjOn f ↑(insert b (s.erase a)) := by
  have hb : b ∉ (s.erase a : Set α) := fun h =>
    (mem_erase.1 h).1 (hs (mem_erase.1 h).2 ha hab.symm)
  show Set.InjOn f ↑(insert b (s.erase a))
  rw [coe_insert, Set.injOn_insert hb]
  refine ⟨hs.mono (coe_subset.2 (erase_subset a s)), ?_⟩
  rintro ⟨c, hc, hcb⟩
  exact (mem_erase.1 hc).1 (hs (mem_erase.1 hc).2 ha (hcb.trans hab.symm))

open _root_.Finset in
/-- (Tau Ceti: `Finset.injOn_insert_erase_iff`) -/
theorem Finset.coe_insert_erase_injOn_iff {α β : Type*} [DecidableEq α] {f : α → β} {s : Finset α}
    {a b : α} (ha : a ∈ s) (hb : b ∉ s) (hab : f a = f b) :
    Set.InjOn f ↑(insert b (s.erase a)) ↔ Set.InjOn f s := by
  have h' (h : Set.InjOn f ↑(insert b (s.erase a))) : Set.InjOn f ↑(insert a ((insert b (s.erase a)).erase b)) :=
    coe_insert_erase_injOn h (mem_insert_self b _) hab.symm
  have h_injOn (h' : Set.InjOn f ↑(insert a ((insert b (s.erase a)).erase b))) : Set.InjOn f ↑s := by
    rwa [erase_insert fun h => hb (mem_of_mem_erase h), insert_erase ha] at h'
  show Set.InjOn f ↑(insert b (s.erase a)) ↔ Set.InjOn f s
  refine ⟨fun h => ?_, fun h => coe_insert_erase_injOn h ha hab⟩
  exact h_injOn (h' h)

open _root_.Finset _root_.Function in
/-- A function that only adds elements reaches a fixed point after at most `|α| - |s|` steps.
(Tau Ceti: `Finset.isFixedPt_iterate_of_card_le_card_add`) -/
theorem Finset.isFixedPt_iterate_of_card_le_card_add {α : Type*} [Fintype α] {f : Finset α → Finset α}
    (hf : ∀ s, s ⊆ f s) {s : Finset α} {n : ℕ} (hn : Fintype.card α ≤ #s + n) :
    IsFixedPt f (f^[n] s) := by
  have h_zero : IsFixedPt f (f^[0] s) ∨ #s + 0 ≤ #(f^[0] s) := by
    simp
  have h_of_isFixedPt (k : ℕ) (hk : IsFixedPt f (f^[k] s)) : IsFixedPt f (f (f^[k] s)) ∨ #s + k + 1 ≤ #(f (f^[k] s)) := .inl hk.apply
  have h_of_not_isFixedPt (k : ℕ) (ih : IsFixedPt f (f^[k] s) ∨ #s + k ≤ #(f^[k] s)) (hk : ¬IsFixedPt f (f^[k] s)) :
      IsFixedPt f (f (f^[k] s)) ∨ #s + k + 1 ≤ #(f (f^[k] s)) :=
    .inr ((ih.resolve_left hk).trans_lt
      (card_lt_card ((hf _).ssubset_of_ne (Ne.symm hk))))
  have h_succ (k : ℕ) (ih : IsFixedPt f (f^[k] s) ∨ #s + k ≤ #(f^[k] s)) :
      IsFixedPt f (f^[k + 1] s) ∨ #s + k + 1 ≤ #(f^[k + 1] s) := by
    rw [iterate_succ_apply']
    by_cases hk : IsFixedPt f (f^[k] s)
    · exact h_of_isFixedPt k hk
    · exact h_of_not_isFixedPt k ih hk
  have h_isFixedPt_or_le (k : ℕ) : IsFixedPt f (f^[k] s) ∨ #s + k ≤ #(f^[k] s) := by
    induction k with
    | zero => exact h_zero
    | succ k ih => exact h_succ k ih
  show IsFixedPt f (f^[n] s)
  refine (h_isFixedPt_or_le n).elim id fun h => ?_
  rw [(card_eq_iff_eq_univ _).1 ((card_le_univ _).antisymm (hn.trans h))]
  exact univ_subset_iff.1 (hf _)

end Paclib
