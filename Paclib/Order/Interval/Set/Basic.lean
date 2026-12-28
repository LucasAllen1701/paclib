/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Interval.Set.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Set in
/-- Induction on intervals with finitely many break points: prove `Q` for intervals with no break point inside, and glue.
(Tau Ceti: `Icc_induction_of_disjoint_Ioo`) -/
theorem Set.Icc_induction_of_disjoint_Ioo {α : Type*} [LinearOrder α] {p : Finset α} {s : Set α}
    {Q : α → α → Prop}
    (hbase : ∀ c d : α, c ≤ d → Icc c d ⊆ s → Disjoint (↑p : Set α) (Ioo c d) → Q c d)
    (hglue : ∀ c m d : α, c ≤ m → m ≤ d → Icc c d ⊆ s → Q c m → Q m d → Q c d) {c d : α}
    (hcd : c ≤ d) (hs : Icc c d ⊆ s) : Q c d := by
  have hbase' (m : α) (p : Finset α)
      (hbase : ∀ c d : α, c ≤ d → Icc c d ⊆ s → Disjoint (↑(insert m p) : Set α) (Ioo c d) → Q c d) :
      ∀ (c d : α), c ≤ d → Icc c d ⊆ s → m ∉ Ioo c d ∧ Disjoint (↑p) (Ioo c d) → Q c d := by
    simpa only [Finset.coe_insert, disjoint_insert_left] using hbase
  have h_of_mem_Ioo (m : α) (p : Finset α) (hbase : ∀ c d : α, c ≤ d → Icc c d ⊆ s → Disjoint (↑(insert m p) : Set α) (Ioo c d) → Q c d)
      (c d : α) (hs : Icc c d ⊆ s) (hdisj : Disjoint (↑p) (Ioo c d)) (hm : m ∈ Ioo c d) : Q c d :=
    hglue c m d hm.1.le hm.2.le hs
      (hbase' m p hbase c m hm.1.le ((Icc_subset_Icc_right hm.2.le).trans hs)
        ⟨by simp, hdisj.mono_right (Ioo_subset_Ioo_right hm.2.le)⟩)
      (hbase' m p hbase m d hm.2.le ((Icc_subset_Icc_left hm.1.le).trans hs)
        ⟨by simp, hdisj.mono_right (Ioo_subset_Ioo_left hm.1.le)⟩)
  have h_insert (m : α) (p : Finset α)
      (ih : (∀ c d : α, c ≤ d → Icc c d ⊆ s → Disjoint (↑p : Set α) (Ioo c d) → Q c d) → ∀ {c d : α}, c ≤ d → Icc c d ⊆ s → Q c d)
      (hbase : ∀ c d : α, c ≤ d → Icc c d ⊆ s → Disjoint (↑(insert m p) : Set α) (Ioo c d) → Q c d) (c d : α) (hcd : c ≤ d)
      (hs : Icc c d ⊆ s) : Q c d := by
    refine ih (fun c d hcd hs hdisj => ?_) hcd hs
    by_cases hm : m ∈ Ioo c d
    · exact h_of_mem_Ioo m p hbase c d hs hdisj hm
    · exact hbase' m p hbase c d hcd hs ⟨hm, hdisj⟩
  have h_empty (hbase : ∀ c d : α, c ≤ d → Icc c d ⊆ s → Disjoint (↑(∅ : Finset α) : Set α) (Ioo c d) → Q c d) (c d : α)
      (hcd : c ≤ d) (hs : Icc c d ⊆ s) : Q c d :=
    hbase c d hcd hs (by simp)
  show Q c d
  induction p using Finset.induction_on generalizing c d with
  | empty => exact h_empty hbase c d hcd hs
  | insert m p _ ih => exact h_insert m p ih hbase c d hcd hs

end Paclib
