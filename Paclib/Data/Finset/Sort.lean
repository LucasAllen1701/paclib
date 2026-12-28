/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finset.Sort`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset in
/-- (Tau Ceti: `Finset.sort_pair`) -/
theorem Finset.sort_pair {α : Type*} (r : α → α → Prop) [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r] [DecidableEq α] {a b : α} (hab : r a b) (hne : a ≠ b) : sort {a, b} r = [a, b] := by
  rw [sort_insert r (fun c hc => mem_singleton.1 hc ▸ hab) (notMem_singleton.2 hne),
    sort_singleton]

open _root_.Finset in
/-- (Tau Ceti: `Finset.sort_erase`) -/
theorem Finset.sort_erase {α : Type*} (r : α → α → Prop) [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r] [DecidableEq α] (s : Finset α) (a : α) : sort (s.erase a) r = (sort s r).erase a :=
  List.Perm.eq_of_pairwise' (pairwise_sort _ r) ((pairwise_sort s r).erase a) <|
    Multiset.coe_eq_coe.1 <| by rw [sort_eq, erase_val, ← Multiset.coe_erase, sort_eq]

open _root_.Finset in
/-- (Tau Ceti: `Finset.flatten_map_sort_filter_eq_sort`) -/
theorem Finset.flatten_map_sort_filter_eq_sort {α β : Type*} [LinearOrder α] [LinearOrder β] {s : Finset α} {f : α → β} (hf : MonotoneOn f s) :
    ((s.image f).sort.map fun y => {x ∈ s | f x = y}.sort).flatten = s.sort := by
  refine List.SortedLT.eq_of_mem_iff ?_ (sortedLT_sort s) fun x => ?_
  · rw [List.sortedLT_iff_pairwise, List.pairwise_flatten, List.pairwise_map]
    refine ⟨fun l hl => ?_, (sortedLT_sort _).pairwise.imp fun {y z} hyz x hx w hw => ?_⟩
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hl
      exact (sortedLT_sort _).pairwise
    · rw [mem_sort, mem_filter] at hx hw
      exact hf.reflect_lt hx.1 hw.1 (hx.2 ▸ hw.2 ▸ hyz)
  · rw [mem_sort, List.mem_flatten]
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨y, -, rfl⟩, hx⟩
      exact (mem_filter.1 ((mem_sort _).1 hx)).1
    · intro hx
      exact ⟨_, ⟨f x, (mem_sort _).2 (mem_image_of_mem f hx), rfl⟩,
        (mem_sort _).2 (mem_filter.2 ⟨hx, rfl⟩)⟩

open _root_.Finset in
/-- (Tau Ceti: `Finset.prod_map_sort_subset`) -/
theorem Finset.prod_map_sort_subset {ι M : Type*} [LinearOrder ι] [Monoid M] {s t : Finset ι} (hst : s ⊆ t) (f : ι → M)
    (hf : ∀ i ∈ t, i ∉ s → f i = 1) :
    (s.sort.map f).prod = (t.sort.map f).prod := by
  classical
  have hfilter : (s.sort.filter fun i => f i != 1) =
      (t.sort.filter fun i => f i != 1) := by
    apply List.Pairwise.eq_of_mem_iff
      ((sortedLT_sort s).pairwise.filter _) ((sortedLT_sort t).pairwise.filter _)
    intro i
    simp only [List.mem_filter, mem_sort, bne_iff_ne]
    constructor
    · exact fun h => ⟨hst h.1, h.2⟩
    · exact fun h => ⟨by_contra fun hi => h.2 (hf i h.1 hi), h.2⟩
  calc
    _ = ((s.sort.filter fun i => f i != 1).map f).prod := by
      simpa only [List.filter_map, Function.comp_def, bne_iff_ne] using
        (List.prod_filter_bne_one (s.sort.map f)).symm
    _ = ((t.sort.filter fun i => f i != 1).map f).prod := by rw [hfilter]
    _ = _ := by
      simpa only [List.filter_map, Function.comp_def, bne_iff_ne] using
        List.prod_filter_bne_one (t.sort.map f)

open _root_.Finset in
/-- (Tau Ceti: `Finset.card_filter_lt_orderEmbOfFin`) -/
theorem Finset.card_filter_lt_orderEmbOfFin {α : Type*} [LinearOrder α] (s : Finset α) {k : ℕ} (h : #s = k) (m : Fin k) :
    #{j ∈ s | j < s.orderEmbOfFin h m} = m := by
  have h_mem_iff (x : α) : x ∈ s ↔ ∃ i, s.orderEmbOfFin h i = x := by
    rw [← Set.mem_range, range_orderEmbOfFin, mem_coe]
  have h_filter_eq_map : {j ∈ s | j < s.orderEmbOfFin h m} = (Iio m).map (s.orderEmbOfFin h).toEmbedding := by
    ext x
    rw [mem_filter, h_mem_iff, mem_map]
    aesop
  show #{j ∈ s | j < s.orderEmbOfFin h m} = m
  rw [h_filter_eq_map, card_map, Fin.card_Iio]

open _root_.Finset in
/-- (Tau Ceti: `Finset.val_le_val_orderEmbOfFin`) -/
theorem Finset.le_coe_orderEmbOfFin {n : ℕ} (s : Finset (Fin n)) {k : ℕ} (h : #s = k) (m : Fin k) :
    (m : ℕ) ≤ s.orderEmbOfFin h m :=
  calc (m : ℕ) = #{x ∈ s | x < s.orderEmbOfFin h m} := (Paclib.Finset.card_filter_lt_orderEmbOfFin s h m).symm
    _ ≤ #(Iio (s.orderEmbOfFin h m)) := card_le_card fun _ hx => mem_Iio.2 (mem_filter.1 hx).2
    _ = s.orderEmbOfFin h m := Fin.card_Iio _

/-- (Tau Ceti: `Nat.sort_Ico`) -/
theorem Nat.sort_Ico_le (a b : ℕ) : (Finset.Ico a b).sort = List.range' a (b - a) := by
  rw [Nat.Ico_eq_range']
  exact List.mergeSort_eq_self _ List.pairwise_le_range'

/-- (Tau Ceti: a step of `Finset.removeNth_orderEmbOfFin_symm_eq` and of `Set.powersetCard.conj_permOfDisjoint_singleton_erase`) -/
theorem Finset.orderEmbOfFin_orderIsoOfFin_symm {α : Type*} [LinearOrder α] (s : Finset α) {k : ℕ} (h : s.card = k) (x : s) :
    s.orderEmbOfFin h ((s.orderIsoOfFin h).symm x) = x :=
  congrArg Subtype.val ((s.orderIsoOfFin h).apply_symm_apply x)

end Paclib
