/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.SupClosed
import Mathlib.Data.Finset.Lattice.Prod
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.SupClosed`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- To prove `P` for finite suprema of elements of `B`, prove it for `⊥` and for `B`, and show that it passes from `U`, `V` and `U ⊓ V` to `U ⊔ V`.
(Tau Ceti: `finset_sup_of_inf_closed`) -/
theorem InfClosed.finset_sup_induction {α : Type*} [DistribLattice α] [OrderBot α]
    (P : α → Prop) {B : Set α} (hB_inf : InfClosed B) (hbot : P ⊥)
    (hbase : ∀ U ∈ B, P U)
    (hsup : ∀ U V, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (s : Finset α) (hs : ∀ V ∈ s, V ∈ B) : P (s.sup id) := by
  classical
  have h1 : ∀ U ∈ B, P (U ⊓ Finset.sup ∅ id) := by
    simpa using fun U (_ : U ∈ B) => hbot
  have hV_1 (V : α) (s : Finset α) (hs : ∀ W ∈ insert V s, W ∈ B) : V ∈ B := hs V (Finset.mem_insert_self V s)
  have hs'_1 (V : α) (s : Finset α) (hs : ∀ W ∈ insert V s, W ∈ B) : ∀ W ∈ s, W ∈ B :=
    fun W hW => hs W (Finset.mem_insert_of_mem hW)
  have h_inf_sup_insert (V : α) (s : Finset α) (ih : (∀ W ∈ s, W ∈ B) → ∀ U ∈ B, (fun U => P (U ⊓ s.sup id)) U) (hs : ∀ W ∈ insert V s, W ∈ B) :
      ∀ U ∈ B, (fun U => P (U ⊓ (insert V s).sup id)) U := by
    intro U hU
    simp only [Finset.sup_insert, id_eq, inf_sup_left]
    apply hsup _ _ (hbase _ (hB_inf hU (hV_1 V s hs))) (ih (hs'_1 V s hs) U hU)
    simpa [inf_assoc, inf_left_comm, inf_comm] using ih (hs'_1 V s hs) (U ⊓ V)
      (hB_inf hU (hV_1 V s hs))
  have hbase_fin (s : Finset α) (hs : ∀ V ∈ s, V ∈ B) :
      ∀ U ∈ B, P (U ⊓ s.sup id) := by
    induction s using Finset.induction_on with
    | empty => exact h1
    | @insert V s _ ih => exact h_inf_sup_insert V s ih hs
  have h3 : P (Finset.sup ∅ id) := by
    simpa using hbot
  have hV_2 (V : α) (s : Finset α) (hs : ∀ W ∈ insert V s, W ∈ B) : V ∈ B := hs V (Finset.mem_insert_self V s)
  have hs'_2 (V : α) (s : Finset α) (hs : ∀ W ∈ insert V s, W ∈ B) : ∀ W ∈ s, W ∈ B :=
    fun W hW => hs W (Finset.mem_insert_of_mem hW)
  have h4 (V : α) (s : Finset α) (ih : (∀ W ∈ s, W ∈ B) → P (s.sup id)) (hs : ∀ W ∈ insert V s, W ∈ B) :
      P ((insert V s).sup id) := by
    simpa only [Finset.sup_insert, id_eq] using
      hsup V (s.sup id) (hbase V (hV_2 V s hs)) (ih (hs'_2 V s hs)) (hbase_fin s (hs'_2 V s hs) V (hV_2 V s hs))
  show P (s.sup id)
  induction s using Finset.induction_on with
  | empty => exact h3
  | @insert V s _ ih => exact h4 V s ih hs

/-- (Tau Ceti: `InfClosed.exists_finset_sup_inf`) -/
theorem InfClosed.exists_finset_sup_inf {α : Type*} [DistribLattice α] [OrderBot α]
    {B : Set α} (hB : InfClosed B) {s t : Finset α}
    (hs : ∀ U ∈ s, U ∈ B) (ht : ∀ U ∈ t, U ∈ B) :
    ∃ r : Finset α, (∀ U ∈ r, U ∈ B) ∧ r.sup id = s.sup id ⊓ t.sup id := by
  classical
  have h_sup_image_fst_inf_snd_prod : (Finset.image (fun p => p.1 ⊓ p.2) (s ×ˢ t)).sup id = s.sup id ⊓ t.sup id := by
    simpa only [Finset.sup_image, Function.comp_def, id_eq] using
      (Finset.sup_inf_sup s t id id).symm
  have h_mem_of_mem_image : ∀ U ∈ Finset.image (fun p => p.1 ⊓ p.2) (s ×ˢ t), U ∈ B := by
    intro W hW
    obtain ⟨⟨U, V⟩, hp, rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨hU, hV⟩ := Finset.mem_product.mp hp
    exact hB (hs U hU) (ht V hV)
  show ∃ r : Finset α, (∀ U ∈ r, U ∈ B) ∧ r.sup id = s.sup id ⊓ t.sup id
  refine ⟨(s ×ˢ t).image (fun p => p.1 ⊓ p.2), ?_, ?_⟩
  · exact h_mem_of_mem_image
  · exact h_sup_image_fst_inf_snd_prod

end Paclib
