/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Set.Finite.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Set in
/-- (Tau Ceti: `Set.forall_exists_injective_iff_infinite`) -/
theorem Set.forall_exists_injective_iff_infinite {α : Type*} (s : Set α) :
    (∀ n : ℕ, ∃ y : Fin n → α, Function.Injective y ∧ ∀ i, y i ∈ s) ↔ s.Infinite := by
  have h_le_ncard (hs : s.Finite) (n : ℕ) (h : ∃ y : Fin n → α, Function.Injective y ∧ ∀ i, y i ∈ s) : n ≤ s.ncard := by
    obtain ⟨y, hy, hys⟩ := h
    simpa using Set.ncard_le_ncard_of_injOn (s := Set.univ) y (fun i _ => hys i) hy.injOn hs
  have h_infinite (h : ∀ n : ℕ, ∃ y : Fin n → α, Function.Injective y ∧ ∀ i, y i ∈ s) : s.Infinite := fun hs =>
    (h_le_ncard hs _ (h (s.ncard + 1))).not_gt s.ncard.lt_succ_self
  have h_exists (hs : s.Infinite) (n : ℕ) : ∃ y : Fin n → α, Function.Injective y ∧ ∀ i, y i ∈ s :=
    ⟨fun i => hs.natEmbedding s i,
      fun i j hij => Fin.val_injective ((hs.natEmbedding s).injective (Subtype.val_injective hij)),
      fun i => (hs.natEmbedding s i).2⟩
  show (∀ n : ℕ, ∃ y : Fin n → α, Function.Injective y ∧ ∀ i, y i ∈ s) ↔ s.Infinite
  exact ⟨h_infinite, h_exists⟩

open _root_.Set _root_.Set.MapsTo in
/-- **Representatives.** If `f` maps `s` into a finite set `T`, then a subset of `s` with at most
as many elements as `T` contains a point of each fibre of `f` on `s`. (abc-lean:
`Set.MapsTo.exists_finset_representatives`) -/
theorem Set.MapsTo.exists_finset_representatives {α β : Type*} {s : Set α} {f : α → β}
    {T : Finset β} (maps : MapsTo f s T) :
    ∃ S : Finset α, ↑S ⊆ s ∧ S.card ≤ T.card ∧ ∀ a ∈ s, ∃ b ∈ S, f b = f a := by
  have h_of_bijOn (S : Set α) (subset : S ⊆ s) (bijective : BijOn f S (f '' s)) :
      ∃ S : Finset α, ↑S ⊆ s ∧ S.card ≤ T.card ∧ ∀ a ∈ s, ∃ b ∈ S, f b = f a := by
    lift S to Finset α using T.finite_toSet.of_injOn (maps.mono_left subset) bijective.injOn
    exact ⟨S, subset, Finset.card_le_card_of_injOn f (maps.mono_left subset) bijective.injOn,
      fun a ha => bijective.surjOn ⟨a, ha, rfl⟩⟩
  show ∃ S : Finset α, ↑S ⊆ s ∧ S.card ≤ T.card ∧ ∀ a ∈ s, ∃ b ∈ S, f b = f a
  obtain ⟨S, subset, bijective⟩ := s.exists_subset_bijOn f
  exact h_of_bijOn S subset bijective

open _root_.Set in
/-- A finite nonempty set with at most `n` elements can be listed, with repetitions, in length
`n`. (abc-lean: `Set.Finite.exists_range_eq`) -/
theorem Set.Finite.exists_range_eq {α : Type*} {s : Set α} (finite : s.Finite)
    (nonempty : s.Nonempty) {n : ℕ} (le : s.ncard ≤ n) :
    ∃ t : Fin n → α, range t = s := by
  have := finite.fintype
  have h_exists_surjective : ∃ t : Fin n → s, t.Surjective :=
    Function.exists_surjective_iff.2
      ⟨⟨fun _ => nonempty.to_subtype.some⟩, Function.Embedding.nonempty_of_card_le (by simpa)⟩
  show ∃ t : Fin n → α, range t = s
  obtain ⟨t, onto⟩ := h_exists_surjective
  exact ⟨(↑) ∘ t, by simp [onto.range_comp]⟩

/-- In characteristic zero, one of the numbers `0, …, |B|` lies outside the finite set `B`.
(abc-lean: `Set.Finite.exists_natCast_notMem`) -/
theorem Set.Finite.exists_le_ncard_and_notMem_natCast {R : Type*} [AddMonoidWithOne R] [CharZero R] {B : Set R}
    (hB : B.Finite) :
    ∃ n ≤ B.ncard, (n : R) ∉ B := by
  by_contra! mem
  exact Nat.not_succ_le_self _ <| Set.le_ncard_of_inj_on_range Nat.cast
    (fun n hn => mem n (Nat.le_of_lt_succ hn)) (fun _ _ _ _ eq => Nat.cast_injective eq) hB

/-- Given a monotone sequence `u` and `n` points, at one of the steps `j ≤ n` no point is passed:
those below `u (j + 1)` are below `u j`. In a linear order the interval `(u j, u (j + 1)]`
contains none of the points. (abc-lean: `Monotone.exists_gap`) -/
theorem Monotone.exists_gap {ι α : Type*} [Fintype ι] [Preorder α] {u : ℕ → α} (mono : Monotone u)
    (a : ι → α) :
    ∃ j ≤ Fintype.card ι, ∀ i, a i ≤ u (j + 1) → a i ≤ u j := by
  have injective (f : Fin (Fintype.card ι + 1) → ι) (new : ∀ (j : Fin (Fintype.card ι + 1)), a (f j) ≤ u (↑j + 1))
      (old : ∀ (j : Fin (Fintype.card ι + 1)), ¬a (f j) ≤ u ↑j) : f.Injective :=
    .of_lt_imp_ne fun j k lt eq => old k (by grw [← eq, new j, mono lt])
  show ∃ j ≤ Fintype.card ι, ∀ (i : ι), a i ≤ u (j + 1) → a i ≤ u j
  by_contra! crowded
  choose f new old using fun j : Fin (Fintype.card ι + 1) => crowded j j.is_le
  simpa using Fintype.card_le_of_injective f (injective f new old)

end Paclib
