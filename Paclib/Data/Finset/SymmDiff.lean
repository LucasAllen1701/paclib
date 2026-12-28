/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finset.SymmDiff`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset in
open scoped symmDiff in
/-- (Tau Ceti: `Finset.card_symmDiff_add_two_mul_card_inter`) -/
theorem Finset.card_symmDiff_add_two_mul_card_inter {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have hsub : s ∩ t ⊆ s ∪ t := inter_subset_left.trans subset_union_left
  have hcard : (s ∆ t).card = (s ∪ t).card - (s ∩ t).card := by
    rw [symmDiff_eq_sup_sdiff_inf, card_sdiff,
      inter_eq_left.2 hsub]
  have hunion := card_union_add_card_inter s t
  have hle : (s ∩ t).card ≤ (s ∪ t).card := card_le_card hsub
  show (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card
  omega

open _root_.Finset in
open scoped symmDiff in
/-- (Tau Ceti: `Finset.even_card_symmDiff_iff`) -/
theorem Finset.even_card_symmDiff_iff {α : Type*} [DecidableEq α] (s t : Finset α) :
    Even (s ∆ t).card ↔ (Even s.card ↔ Even t.card) := by
  have h := card_symmDiff_add_two_mul_card_inter s t
  show Even (s ∆ t).card ↔ (Even s.card ↔ Even t.card)
  simp only [Nat.even_iff]
  omega

end Paclib
