/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.GroupTheory.Index
import Paclib.GroupTheory.GroupAction.Defs

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.GroupTheory.Index`.
-/

namespace Paclib

open _root_.Equiv MulAction
variable {A X : Type*} [Group A] [MulAction A X]

/-- The index of a stabilizer is at most the number of possible images. (crypto-notes:
`PermGroups.relIndex_stabilizer_le`) -/
theorem relIndex_stabilizer_le {G : Subgroup A} {Γ : Finset X} {p : X} (b : A) (h : ∀ g ∈ G, (b * g) • p ∈ Γ) :
    (stabilizer A p).relIndex G ≤ Γ.card := by
  choose rep spec using QuotientGroup.mk_surjective (s := (stabilizer A p).subgroupOf G)
  show (stabilizer A p).relIndex G ≤ Γ.card
  refine (Nat.card_le_card_of_injective (fun c => (⟨_, h _ (rep c).2⟩ : {q // q ∈ Γ})) fun c d eq => ?_).trans
    (Nat.card_eq_finsetCard Γ).le
  rw [← spec c, ← spec d]
  exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (inv_mul_mem_stabilizer.2
    (MulAction.injective b (by simpa only [mul_smul] using congrArg Subtype.val eq.symm))))

end Paclib
