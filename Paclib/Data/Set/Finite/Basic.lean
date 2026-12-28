/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Set.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Set.Finite.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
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

end Paclib
