/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.CompactlyGenerated.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (Tau Ceti: `iSupIndep.finite_ne_bot_of_isCompactElement`) -/
theorem iSupIndep.finite_ne_bot_of_isCompactElement {α ι : Type*} [CompleteLattice α]
    {a : ι → α} (ha : iSupIndep a)
    (hc : IsCompactElement (⨆ i, a i)) : {i | a i ≠ ⊥}.Finite := by
  have h_of_iSup_le_iSup_iSup_const (s : Finset ι) (hs : ⨆ i, a i ≤ ⨆ i ∈ s, a i) : {i | a i ≠ ⊥}.Finite := by
    refine s.finite_toSet.subset fun i hi => ?_
    by_contra his
    exact hi ((ha.disjoint_biSup his).eq_bot_of_le ((le_iSup a i).trans hs))
  show {i | a i ≠ ⊥}.Finite
  obtain ⟨s, hs⟩ := hc.exists_finset_of_le_iSup a le_rfl
  exact h_of_iSup_le_iSup_iSup_const s hs

/-- (Tau Ceti: `iSupIndep.iSup₂_inf_iSup_eq_iSup₂`) -/
theorem iSupIndep.iSup₂_inf_iSup_eq_iSup₂ {α ι : Type*} [CompleteLattice α]
    [IsModularLattice α] [IsCompactlyGenerated α] {A B : ι → α}
    (hA : iSupIndep A) (hB : ∀ i, B i ≤ A i) (P : ι → Prop) :
    (⨆ (i) (_ : P i), A i) ⊓ ⨆ i, B i = ⨆ (i) (_ : P i), B i := by
  have hle : (⨆ (i) (_ : P i), B i) ≤ ⨆ (i) (_ : P i), A i := iSup₂_mono fun i _ => hB i
  have h_disjoint_iSup : Disjoint (⨆ (i) (_ : P i), A i) (⨆ (i) (_ : ¬ P i), A i) := by
    simpa only [Set.mem_ofPred_eq] using
      hA.disjoint_biSup_biSup (s := {i | P i}) (t := {i | ¬ P i})
        (Set.disjoint_left.2 fun i hi hi' => hi' hi)
  have hdisj : Disjoint (⨆ (i) (_ : P i), A i) (⨆ (i) (_ : ¬ P i), B i) := by
    exact h_disjoint_iSup.mono_right (iSup₂_mono fun i _ => hB i)
  show (⨆ (i) (_ : P i), A i) ⊓ ⨆ i, B i = ⨆ (i) (_ : P i), B i
  rw [iSup_split B P, inf_comm, sup_inf_assoc_of_le _ hle, inf_comm, hdisj.eq_bot, sup_bot_eq]

/-- An order isomorphism takes compact elements to compact elements. (Tau Ceti: a step in `OrderIso.isCompactElement_iff`) -/
theorem IsCompactElement.map_orderIso {α β : Type*} [Preorder α] [Preorder β] {a : α} (ha : IsCompactElement a) (f : α ≃o β) :
    IsCompactElement (f a) := by
  intro s u hs hdir hlub hle
  show ∃ x ∈ s, f a ≤ x
  obtain ⟨x, ⟨y, hy, rfl⟩, hay⟩ := ha (f.symm '' s) (f.symm u) (hs.image _) (hdir.mono_comp fun _ _ h => f.symm.monotone h)
    (f.symm.isLUB_image'.mpr hlub) (f.le_symm_apply.mpr hle)
  exact ⟨y, hy, f.le_symm_apply.mp hay⟩

/-- (Tau Ceti: `OrderIso.isCompactElement_iff`) -/
theorem OrderIso.isCompactElement_iff {α β : Type*} [Preorder α] [Preorder β] (f : α ≃o β) {a : α} :
    IsCompactElement (f a) ↔ IsCompactElement a :=
  ⟨fun h => by simpa using IsCompactElement.map_orderIso h f.symm, fun h => IsCompactElement.map_orderIso h f⟩

end Paclib
