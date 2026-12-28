/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise
import Mathlib.Order.Partition.Equipartition
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Partition.Equipartition`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.exists_card_parts_le_card_le`) -/
theorem Finpartition.exists_card_parts_le_card_le {ι : Type*} [DecidableEq ι] (s : Finset ι) {k : ℕ}
    (hk : k ≠ 0) :
    ∃ E : Finpartition s, E.parts.card ≤ k ∧ ∀ A ∈ E.parts, A.card ≤ s.card / k + 1 := by
  have h_of_card_lt (hsk : #s < k) : ∃ E : Finpartition s, E.parts.card ≤ k ∧ ∀ A ∈ E.parts, A.card ≤ s.card / k + 1 := by
    refine ⟨⊥, ((card_bot s).trans_lt hsk).le, fun A hA => ?_⟩
    obtain ⟨a, -, rfl⟩ := mem_bot_iff.1 hA
    simp
  have h_of_le_card (hks : k ≤ #s) : ∃ E : Finpartition s, E.parts.card ≤ k ∧ ∀ A ∈ E.parts, A.card ≤ s.card / k + 1 := by
    obtain ⟨E, hE, hcard⟩ := exists_equipartition_card_eq s hk hks
    exact ⟨E, hcard.le, fun A hA => hcard ▸ hE.card_part_le_average_add_one hA⟩
  show ∃ E : Finpartition s, E.parts.card ≤ k ∧ ∀ A ∈ E.parts, A.card ≤ s.card / k + 1
  obtain hks | hsk := le_or_gt k s.card
  · exact h_of_le_card hks
  · exact h_of_card_lt hsk

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.IsEquipartition.card_parts_mul_sup_card_lt`) -/
theorem Finpartition.IsEquipartition.card_parts_mul_sup_parts_card_lt {V : Type*} [DecidableEq V] {s : Finset V} {P : Finpartition s} (hP : P.IsEquipartition)
    (hs : s.Nonempty) : #P.parts * P.parts.sup card < #s + #P.parts := by
  have hle (A : Finset V) (hA : A ∈ P.parts) (hmax : P.parts.sup card = #A) (B) (hB : B ∈ P.parts) :
      P.parts.sup card ≤ #B + 1 := by
    rw [hmax]
    exact hP hA hB
  have hlt (A : Finset V) (hA : A ∈ P.parts) (hmax : P.parts.sup card = #A) :
      (∑ _B ∈ P.parts, P.parts.sup card) < ∑ B ∈ P.parts, (#B + 1) := by
    apply sum_lt_sum (fun B hB => hle A hA hmax B hB)
    exact ⟨A, hA, by omega⟩
  show #P.parts * P.parts.sup card < #s + #P.parts
  obtain ⟨A, hA, hmax⟩ := exists_mem_eq_sup P.parts (P.parts_nonempty hs.ne_empty) card
  simpa [sum_add_distrib, P.sum_card_parts, mul_comm] using hlt A hA hmax

end Paclib
