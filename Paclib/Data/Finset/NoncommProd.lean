/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finset.NoncommProd`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset in
/-- (Tau Ceti: `Finset.noncommProd_subset`) -/
theorem Finset.noncommProd_subset {α G : Type*} [Monoid G] {s t : Finset α} (hst : s ⊆ t) (f : α → G)
    (comm : (t : Set α).Pairwise (fun a b => Commute (f a) (f b)))
    (hf : ∀ a ∈ t, a ∉ s → f a = 1) :
    s.noncommProd f (comm.mono (coe_subset.mpr hst)) = t.noncommProd f comm := by
  classical
  have hc : ((s ∪ t \ s : Finset α) : Set α).Pairwise (fun a b => Commute (f a) (f b)) := by
    simpa only [union_sdiff_of_subset hst] using comm
  have hz : (t \ s).noncommProd f (comm.mono (coe_subset.mpr sdiff_subset)) = 1 := by
    simpa using noncommProd_eq_pow_card (t \ s) f _ 1
      (fun a ha => hf a (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2)
  have hu := noncommProd_union_of_disjoint (disjoint_sdiff_self_right : Disjoint s (t \ s)) f hc
  show s.noncommProd f (Set.Pairwise.mono (coe_subset.mpr hst) comm) = t.noncommProd f comm
  simpa only [union_sdiff_of_subset hst, hz, mul_one] using hu.symm

open _root_.Finset in
/-- (Tau Ceti: `Finset.noncommProd_map`) -/
theorem Finset.noncommProd_map {α β G : Type*} [Monoid G] (s : Finset α) (e : α ↪ β) (f : β → G)
    (comm : (s.map e : Set β).Pairwise (fun a b => Commute (f a) (f b))) :
    (s.map e).noncommProd f comm = s.noncommProd (fun a => f (e a))
      (fun a ha b hb hab => comm (mem_map.mpr ⟨a, ha, rfl⟩)
        (mem_map.mpr ⟨b, hb, rfl⟩) (e.injective.ne hab)) := by
  simp only [noncommProd, map_val, Multiset.map_map, Function.comp_def]

open _root_.Finset in
/-- (Tau Ceti: `Finset.noncommProd_inv`) -/
theorem Finset.noncommProd_inv {α G : Type*} [DivisionMonoid G] (s : Finset α) (f : α → G)
    (comm : (s : Set α).Pairwise (fun a b => Commute (f a) (f b))) :
    s.noncommProd (fun a => (f a)⁻¹) (fun _ ha _ hb hab => (comm ha hb hab).inv_inv) =
      (s.noncommProd f comm)⁻¹ := by
  have hc (a : α) (s : Finset α) (ha : a ∉ s) (comm : (cons a s ha : Set α).Pairwise (fun a b => Commute (f a) (f b))) :
      (s : Set α).Pairwise (fun a b => Commute (f a) (f b)) :=
    comm.mono (fun _ => mem_cons_of_mem)
  have h_noncommProd_cons_inv (a : α) (s : Finset α) (ha : a ∉ s)
      (ih : ∀ (comm : (s : Set α).Pairwise fun a b => Commute (f a) (f b)),
        (s.noncommProd (fun a => (f a)⁻¹) fun x ha x_1 hb hab => Commute.inv_inv (comm ha hb hab)) = (s.noncommProd f comm)⁻¹)
      (comm : (cons a s ha : Set α).Pairwise (fun a b => Commute (f a) (f b))) :
      (cons a s ha).noncommProd (fun a => (f a)⁻¹) (fun _ ha _ hb hab => (comm ha hb hab).inv_inv) =
        ((cons a s ha).noncommProd f comm)⁻¹ := by
    calc
      _ = (f a)⁻¹ * s.noncommProd (fun a => (f a)⁻¹)
          (fun _ hx _ hy hxy => (hc a s ha comm hx hy hxy).inv_inv) := noncommProd_cons _ _ _ _ _
      _ = (f a)⁻¹ * (s.noncommProd f (hc a s ha comm))⁻¹ := by rw [ih]
      _ = (s.noncommProd f (hc a s ha comm))⁻¹ * (f a)⁻¹ :=
        (noncommProd_commute s f (hc a s ha comm) (f a)
          (fun b hb => comm.forall₂ (mem_cons_self _ _) (mem_cons_of_mem hb))).inv_inv.eq
      _ = _ := by rw [noncommProd_cons, mul_inv_rev]
  have h_empty (comm : ((∅ : Finset α) : Set α).Pairwise (fun a b => Commute (f a) (f b))) :
      (∅ : Finset α).noncommProd (fun a => (f a)⁻¹) (fun _ ha _ hb hab => (comm ha hb hab).inv_inv) =
        ((∅ : Finset α).noncommProd f comm)⁻¹ :=
    (noncommProd_empty _ _).trans inv_one.symm
  show s.noncommProd (fun a => (f a)⁻¹) (fun _ ha _ hb hab => (comm ha hb hab).inv_inv) = (s.noncommProd f comm)⁻¹
  induction s using Finset.cons_induction_on with
  | empty => exact h_empty comm
  | cons a s ha ih => exact h_noncommProd_cons_inv a s ha ih comm

end Paclib
