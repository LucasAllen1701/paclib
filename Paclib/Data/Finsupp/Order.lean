/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finsupp.Order`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finsupp in
/-- An antitone finitely supported function on an order without a maximum is nonnegative.
(Tau Ceti: `Finsupp.nonneg_of_antitone`) -/
theorem Finsupp.nonneg_of_antitone {α : Type*} [Zero α] {ι : Type*} [Preorder ι] [NoMaxOrder ι] [Preorder α] {f : ι →₀ α}
    (hf : Antitone f) (i : ι) : 0 ≤ f i := by
  obtain ⟨j, hij, hj⟩ := (Set.Ici_infinite i).exists_notMem_finset f.support
  exact notMem_support_iff.mp hj ▸ hf hij

/-- On an infinite type the zeros of a finitely supported function have `Set.ncard` zero, as they are infinitely many.
(Tau Ceti: `Finsupp.ncard_ofPred_eq_zero_of_infinite`) -/
theorem Finsupp.ncard_setOf_eq_zero {α ι : Type*} [Zero α] [Infinite ι] (f : ι →₀ α) : {i | f i = 0}.ncard = 0 :=
  Set.Infinite.ncard <| f.support.finite_toSet.infinite_compl.mono fun i hi => by simpa using hi

open _root_.Finsupp in
/-- The number of times that a nonnegative finitely supported function takes a value that is not positive is zero, as a `Set.ncard`.
(Tau Ceti: `Finsupp.ncard_ofPred_eq_zero_of_nonneg_of_not_pos`) -/
theorem Finsupp.ncard_setOf_eq_of_nonneg_of_not_pos {α ι : Type*} [Zero α] [Infinite ι] [PartialOrder α] {f : ι →₀ α}
    (hf : ∀ i, 0 ≤ f i) {a : α} (ha : ¬ 0 < a) : {i | f i = a}.ncard = 0 := by
  have h_setOf_eq (ha0 : a ≠ 0) : {i | f i = a} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i (hi : f i = a) =>
      ha <| (hi ▸ hf i).lt_of_ne' ha0
  have h_of_ne_zero (ha0 : a ≠ 0) : {i | f i = a}.ncard = 0 := by
    rw [h_setOf_eq ha0, Set.ncard_empty]
  show {i | f i = a}.ncard = 0
  rcases eq_or_ne a 0 with rfl | ha0
  · exact ncard_setOf_eq_zero f
  · exact h_of_ne_zero ha0

open _root_.Finsupp in
/-- An antitone finitely supported sequence is determined by how often it takes each positive value.
(Tau Ceti: `Finsupp.eq_of_antitone_of_ncard_eq`) -/
theorem Finsupp.eq_of_antitone_of_ncard_eq {α : Type*} [Zero α] [PartialOrder α] {f g : ℕ →₀ α}
    (hf : Antitone f) (hg : Antitone g)
    (h : ∀ a > 0, {i | f i = a}.ncard = {i | g i = a}.ncard) : f = g := by
  have h_ne_zero (f g : ℕ →₀ α) (hg : Antitone g) (i : ℕ) (hi : ¬f i ≤ g i) : f i ≠ 0 := fun h0 => hi (h0 ▸ nonneg_of_antitone hg i)
  have h_lt (f g : ℕ →₀ α) (hg : Antitone g) (i : ℕ) (hi : ¬f i ≤ g i) (j : ℕ) (hj : g j = f i) : j < i :=
    lt_of_not_ge fun hij => hi (hj ▸ hg hij)
  have h_subset (f g : ℕ →₀ α) (hg : Antitone g) (i : ℕ) (hfg : ∀ j < i, f j = g j) (hi : ¬f i ≤ g i) : {j | g j = f i} ⊆ {j | f j = f i} :=
    fun j hj => (hfg j (h_lt f g hg i hi j hj)).trans hj
  have h_ssubset (f g : ℕ →₀ α) (hg : Antitone g) (i : ℕ) (hfg : ∀ j < i, f j = g j) (hi : ¬f i ≤ g i) : {j | g j = f i} ⊂ {j | f j = f i} :=
    ⟨h_subset f g hg i hfg hi, fun h => hi (h (rfl : f i = f i)).ge⟩
  have h_finite (f : ℕ →₀ α) (i : ℕ) (hi : f i ≠ 0) : {j | f j = f i}.Finite :=
    f.support.finite_toSet.subset fun j (hj : f j = f i) => mem_support_iff.2 (hj ▸ hi)
  have h_apply_le (f g : ℕ →₀ α) (hg : Antitone g) (i : ℕ) (hfg : ∀ j < i, f j = g j)
      (h : ∀ a, {i | f i = a}.ncard = {i | g i = a}.ncard) : f i ≤ g i :=
    not_not.1 fun hi => (Set.ncard_lt_ncard (h_ssubset f g hg i hfg hi) (h_finite f i (h_ne_zero f g hg i hi))).ne (h _).symm
  have h_ncard_of_not_pos (a : α) (ha : ¬0 < a) : {i | f i = a}.ncard = {i | g i = a}.ncard := by
    rw [ncard_setOf_eq_of_nonneg_of_not_pos (nonneg_of_antitone hf) ha,
      ncard_setOf_eq_of_nonneg_of_not_pos (nonneg_of_antitone hg) ha]
  have h_ncard (a : α) : {i | f i = a}.ncard = {i | g i = a}.ncard := by
    by_cases ha : 0 < a
    · exact h a ha
    · exact h_ncard_of_not_pos a ha
  have h_ind (i : ℕ) (ih : ∀ j < i, f j = g j) : f i = g i :=
    le_antisymm (h_apply_le f g hg i ih h_ncard) (h_apply_le g f hf i (fun j hj => (ih j hj).symm) fun a => (h_ncard a).symm)
  show f = g
  ext i
  induction i using Nat.strong_induction_on with
  | ind i ih => exact h_ind i ih

open _root_.Finsupp in
/-- `single u 1` lies below `f` exactly if `u` is in the support of `f`.
(Tau Ceti: `Finsupp.single_one_le_iff`) -/
theorem Finsupp.single_one_le_iff {σ : Type*} {f : σ →₀ ℕ} {u : σ} :
    single u 1 ≤ f ↔ u ∈ f.support := by
  rw [single_le_iff, Nat.one_le_iff_ne_zero, mem_support_iff]

open _root_.Finsupp in
/-- For `u ≠ v`, `single u 1 + single v 1` lies below `f` exactly if `u` and `v` are in the support of `f`.
(Tau Ceti: `Finsupp.single_one_add_single_one_le_iff`) -/
theorem Finsupp.single_one_add_single_one_le_iff {σ : Type*} {f : σ →₀ ℕ} {u v : σ} (huv : u ≠ v) :
    single u 1 + single v 1 ≤ f ↔ u ∈ f.support ∧ v ∈ f.support := by
  classical
  have h_apply_left (hu : u ∈ f.support) : (single u 1 + single v 1 : σ →₀ ℕ) u ≤ f u := by
    simpa [huv, huv.symm] using single_le_iff.1 (single_one_le_iff.2 hu)
  have h_apply_right (hv : v ∈ f.support) : (single u 1 + single v 1 : σ →₀ ℕ) v ≤ f v := by
    simpa [huv, huv.symm] using single_le_iff.1 (single_one_le_iff.2 hv)
  have h_apply_of_ne (w : σ) (hwu : w ≠ u) (hwv : w ≠ v) : (single u 1 + single v 1 : σ →₀ ℕ) w ≤ f w := by
    simp [hwu, hwv]
  have h_le (hu : u ∈ f.support) (hv : v ∈ f.support) : single u 1 + single v 1 ≤ f := by
    intro w
    rcases eq_or_ne w u with rfl | hwu
    · exact h_apply_left hu
    rcases eq_or_ne w v with rfl | hwv
    · exact h_apply_right hv
    · exact h_apply_of_ne w hwu hwv
  show single u 1 + single v 1 ≤ f ↔ u ∈ f.support ∧ v ∈ f.support
  exact ⟨fun h => ⟨single_one_le_iff.1 (le_self_add.trans h), single_one_le_iff.1 (le_add_self.trans h)⟩, fun h => h_le h.1 h.2⟩

end Paclib
