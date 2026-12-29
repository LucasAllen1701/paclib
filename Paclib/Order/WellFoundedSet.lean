/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.WellFoundedSet`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Set in
/-- A set is well-founded if the part of it below each of its elements is. (The general form of `Set.IsPWO.of_finite_inter_Iic` below) -/
theorem Set.isWF_iff_forall_inter_Iic {α : Type*} [Preorder α] {s : Set α} : s.IsWF ↔ ∀ a ∈ s, (s ∩ Iic a).IsWF := by
  have h_isWF (hs : ∀ a ∈ s, (s ∩ Iic a).IsWF) : s.IsWF :=
    isWF_iff_no_descending_seq.2 fun f hf h =>
      isWF_iff_no_descending_seq.1 (hs (f 0) (h 0)) f hf fun n => ⟨h n, hf.antitone n.zero_le⟩
  show s.IsWF ↔ ∀ a ∈ s, (s ∩ Iic a).IsWF
  exact ⟨fun hs a _ => hs.mono inter_subset_left, h_isWF⟩

open _root_.Set in
/-- (Tau Ceti: `Set.IsPWO.of_finite_inter_Iic`) -/
theorem Set.IsPWO.of_finite_inter_Iic {α : Type*} [LinearOrder α] {s : Set α} (hs : ∀ a ∈ s, (s ∩ Iic a).Finite) : s.IsPWO :=
  (Set.isWF_iff_forall_inter_Iic.2 fun a ha => (hs a ha).isWF).isPWO

end Paclib
