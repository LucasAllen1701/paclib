/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Set.Countable
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Set.Countable`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Set in
/-- If each of countably many predicates holds at countably many points or fails at countably many, they are all constant off one countable set.
(Tau Ceti: `exists_countable_exceptions_of_splits`) -/
theorem Set.exists_countable_forall_iff {X ι : Type*} [Countable ι] {P : ι → X → Prop}
    (hsplit : ∀ i, {x | P i x}.Countable ∨ {x | ¬ P i x}.Countable) :
    ∃ N : Set X, N.Countable ∧ ∀ x ∉ N, ∀ y ∉ N, ∀ i, P i x ↔ P i y := by
  classical
  let S : ι → Set X := fun i => if {x | P i x}.Countable then {x | P i x} else {x | ¬ P i x}
  have h_countable_of_countable_setOf (i : ι) (h : {x | P i x}.Countable) : (S i).Countable := by
    simp [S, h]
  have h_countable_of_not_countable (i : ι) (h : ¬{x | P i x}.Countable) : (S i).Countable := by
    simpa [S, h] using (hsplit i).resolve_left h
  have hS (i : ι) : (S i).Countable := by
    by_cases h : {x | P i x}.Countable
    · exact h_countable_of_countable_setOf i h
    · exact h_countable_of_not_countable i h
  have hx' (i : ι) (x : X) (hx : x ∉ S i) (h : {x | P i x}.Countable) : ¬P i x := by
    simpa only [S, h, ite_true, mem_ofPred_eq] using hx
  have hy' (i : ι) (y : X) (hy : y ∉ S i) (h : {x | P i x}.Countable) : ¬P i y := by
    simpa only [S, h, ite_true, mem_ofPred_eq] using hy
  have hx'_1 (i : ι) (x : X) (hx : x ∉ S i) (h : ¬{x | P i x}.Countable) : P i x := by
    simpa only [S, h, ite_false, mem_ofPred_eq, not_not] using hx
  have hy'_1 (i : ι) (y : X) (hy : y ∉ S i) (h : ¬{x | P i x}.Countable) : P i y := by
    simpa only [S, h, ite_false, mem_ofPred_eq, not_not] using hy
  have h_iff_of_countable (i : ι) (x : X) (hx : x ∉ S i) (y : X) (hy : y ∉ S i) (h : {x | P i x}.Countable) : P i x ↔ P i y :=
    iff_of_false (hx' i x hx h) (hy' i y hy h)
  have h_iff_of_not_countable (i : ι) (x : X) (hx : x ∉ S i) (y : X) (hy : y ∉ S i) (h : ¬{x | P i x}.Countable) : P i x ↔ P i y :=
    iff_of_true (hx'_1 i x hx h) (hy'_1 i y hy h)
  have hoff (i : ι) (x : X) (hx : x ∉ S i) (y : X) (hy : y ∉ S i) : P i x ↔ P i y := by
    by_cases h : {x | P i x}.Countable
    · exact h_iff_of_countable i x hx y hy h
    · exact h_iff_of_not_countable i x hx y hy h
  have h_notMem (x : X) (hx : x ∉ ⋃ i, S i) (i : ι) : x ∉ S i := fun h => hx (mem_iUnion_of_mem i h)
  show ∃ N : Set X, N.Countable ∧ ∀ x ∉ N, ∀ y ∉ N, ∀ i, P i x ↔ P i y
  refine ⟨⋃ i, S i, countable_iUnion hS, fun x hx y hy i => hoff i x ?_ y ?_⟩
  · exact h_notMem x hx i
  · exact h_notMem y hy i

open _root_.Setoid in
/-- (Tau Ceti: `Setoid.countable_quotient_comap_val_iff`) -/
theorem Setoid.countable_quotient_comap_val_iff {α : Type*} {s : Setoid α} {K : Set α} :
    Countable (Quotient (s.comap ((↑) : K → α))) ↔ (Quotient.mk s '' K).Countable := by
  rw [(comapQuotientEquiv _ _).countable_iff, Set.countable_coe_iff, Set.range_comp,
    Subtype.range_coe]

/-- (Tau Ceti: `Set.Countable.range_min`, there for `min`) -/
theorem Set.Countable.range_map₂ {α β γ δ : Type*} {f : α → β} {g : α → γ} (hf : (Set.range f).Countable)
    (hg : (Set.range g).Countable) (op : β → γ → δ) : (Set.range fun x => op (f x) (g x)).Countable :=
  (hf.image2 hg op).mono (Set.range_subset_iff.2 fun x => Set.mem_image2_of_mem (Set.mem_range_self x) (Set.mem_range_self x))

/-- (Tau Ceti: `Finset.countable_range_sup`) -/
theorem Finset.countable_range_sup {κ α Ω : Type*} [SemilatticeSup α] [OrderBot α] (s : Finset κ) {f : κ → Ω → α}
    (hf : ∀ j ∈ s, (Set.range (f j)).Countable) : (Set.range fun ω => s.sup fun j => f j ω).Countable := by
  have h_countable_range_sup := Finset.sup_induction (p := fun g : Ω → α => (Set.range g).Countable)
    ((Set.countable_singleton (⊥ : α)).mono (by simp)) (fun a ha b hb => Set.Countable.range_map₂ ha hb (· ⊔ ·)) hf
  have heq : s.sup f = fun ω => s.sup fun j => f j ω := funext (s.sup_apply f)
  show (Set.range fun ω => s.sup fun j => f j ω).Countable
  exact heq ▸ h_countable_range_sup

end Paclib
