/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.GroupTheory.Index
import Paclib.GroupTheory.GroupAction.Defs

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.GroupTheory.Index`.

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Equiv _root_.MulAction
variable {A X : Type*} [Group A] [MulAction A X]

/-- The index of a stabilizer is at most the number of possible images. (crypto-notes:
`PermGroups.relIndex_stabilizer_le`) -/
theorem relIndex_stabilizer_le_card {G : Subgroup A} {Γ : Finset X} {p : X} (b : A) (h : ∀ g ∈ G, (b * g) • p ∈ Γ) :
    (stabilizer A p).relIndex G ≤ Γ.card := by
  have h_mk_mul_smul_injective (rep : G ⧸ (stabilizer A p).subgroupOf G → G) (spec : ∀ c, QuotientGroup.mk (rep c) = c) :
      Function.Injective fun c => (⟨_, h _ (rep c).2⟩ : {q // q ∈ Γ}) := by
    intro c d eq
    rw [← spec c, ← spec d]
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (inv_mul_mem_stabilizer_iff.2
      (MulAction.injective b (by simpa only [mul_smul] using congrArg Subtype.val eq.symm))))
  show (stabilizer A p).relIndex G ≤ Γ.card
  choose rep spec using QuotientGroup.mk_surjective (s := (stabilizer A p).subgroupOf G)
  exact (Nat.card_le_card_of_injective _ (h_mk_mul_smul_injective rep spec)).trans (Nat.card_eq_finsetCard Γ).le

open _root_.Subgroup in
/-- The index of `H ∩ K` in `K` is at most the index of `H`, if that is finite. (abc-lean:
`Subgroup.relIndex_le_index`) -/
theorem Subgroup.relIndex_le_index {G : Type*} [Group G] {H K : Subgroup G} [H.FiniteIndex] :
    H.relIndex K ≤ H.index :=
  (relIndex_le_of_le_right le_top (by simpa using index_ne_zero)).trans_eq (relIndex_top_right H)

end Paclib
