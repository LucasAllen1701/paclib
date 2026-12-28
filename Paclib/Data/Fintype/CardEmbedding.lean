/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Fintype.CardEmbedding`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset _root_.Function _root_.Fintype in
/-- (Tau Ceti: `Fintype.card_subtype_injective`) -/
theorem Fintype.card_subtype_injective {α β : Type*} [Fintype α] [Fintype β]
    [Fintype {f : α → β // Function.Injective f}] :
    card {f : α → β // Function.Injective f} = (card β).descFactorial (card α) := by
  rw [card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), card_embedding_eq]

open _root_.Finset _root_.Function _root_.Nat in
/-- (Tau Ceti: `Nat.card_embedding_mem_le_prod`) -/
theorem Nat.card_embedding_mem_le_prod {ι V : Type*} [Fintype ι] (c : ι → Finset V) :
    Nat.card {f : ι ↪ V // ∀ i, f i ∈ c i} ≤ ∏ i, #(c i) := by
  classical
  rw [← Fintype.card_piFinset, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun f => ⟨f.1, Fintype.mem_piFinset.2 f.2⟩) fun f g h =>
    Subtype.ext (Embedding.ext (congrFun (congrArg Subtype.val h)))

end Paclib
