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
  rcases eq_or_ne a 0 with rfl | ha0
  · exact ncard_setOf_eq_zero f
  · have : {i | f i = a} = ∅ := Set.eq_empty_of_forall_notMem fun i (hi : f i = a) =>
      ha <| (hi ▸ hf i).lt_of_ne' ha0
    rw [this, Set.ncard_empty]

open _root_.Finsupp in
/-- An antitone finitely supported sequence is determined by how often it takes each positive value.
(Tau Ceti: `Finsupp.eq_of_antitone_of_ncard_eq`) -/
theorem Finsupp.eq_of_antitone_of_ncard_eq {α : Type*} [Zero α] [PartialOrder α] {f g : ℕ →₀ α}
    (hf : Antitone f) (hg : Antitone g)
    (h : ∀ a > 0, {i | f i = a}.ncard = {i | g i = a}.ncard) : f = g := by
  have le_of_antitone_of_ncard_eq : ∀ {f g : ℕ →₀ α}, Antitone g → ∀ {i : ℕ},
      (∀ j < i, f j = g j) → (∀ a, {i | f i = a}.ncard = {i | g i = a}.ncard) → f i ≤ g i := by
    intro f g hg i hfg h
    by_contra hi
    have hfi : f i ≠ 0 := fun hfi => hi (hfi ▸ nonneg_of_antitone hg i)
    refine (Set.ncard_lt_ncard ⟨fun j hj => ?_, fun h => ?_⟩ <|
      f.support.finite_toSet.subset (t := {j | f j = f i}) fun j (hj : f j = f i) =>
        mem_support_iff.mpr (hj ▸ hfi)).ne
        (h _).symm
    · have hji : j < i := lt_of_not_ge fun hij => hi (hj ▸ hg hij)
      exact (hfg j hji).trans hj
    · exact hi (h (rfl : f i = f i)).ge
  have h' (a : α) : {i | f i = a}.ncard = {i | g i = a}.ncard := by
    by_cases ha : 0 < a
    · exact h a ha
    · rw [ncard_setOf_eq_of_nonneg_of_not_pos (nonneg_of_antitone hf) ha,
        ncard_setOf_eq_of_nonneg_of_not_pos (nonneg_of_antitone hg) ha]
  ext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    exact le_antisymm (le_of_antitone_of_ncard_eq hg ih h')
      (le_of_antitone_of_ncard_eq hf (fun j hj => (ih j hj).symm) fun a => (h' a).symm)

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
  refine ⟨fun h => ⟨single_one_le_iff.1 (le_self_add.trans h),
      single_one_le_iff.1 (le_add_self.trans h)⟩,
    fun ⟨hu, hv⟩ w => ?_⟩
  classical
  rcases eq_or_ne w u with rfl | hwu
  · simpa [huv, huv.symm] using single_le_iff.1 (single_one_le_iff.2 hu)
  rcases eq_or_ne w v with rfl | hwv
  · simpa [huv, huv.symm] using single_le_iff.1 (single_one_le_iff.2 hv)
  · simp [hwu, hwv]

end Paclib
