/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finsupp.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finsupp in
/-- A sum of two functions with supports in disjoint sets determines both.
(Tau Ceti: `Finsupp.injOn_add_of_disjoint`) -/
theorem Finsupp.injOn_add_of_disjoint {α M : Type*} [AddZeroClass M] {s t : Set α} (h : Disjoint s t) :
    Set.InjOn (fun p : (α →₀ M) × (α →₀ M) => p.1 + p.2)
      {p | ↑p.1.support ⊆ s ∧ ↑p.2.support ⊆ t} := by
  classical
  have h_filter_eq_self {u : Set α} {f : α →₀ M} (hf : ↑f.support ⊆ u) : f.filter (· ∈ u) = f :=
    (filter_eq_self_iff _ _).2 fun x hx => hf (mem_support_iff.2 hx)
  have h_filter_eq_zero {u v : Set α} (huv : Disjoint u v) {f : α →₀ M} (hf : ↑f.support ⊆ v) :
      f.filter (· ∈ u) = 0 :=
    (filter_eq_zero_iff _ _).2 fun x hx => notMem_support_iff.1 fun hx' =>
      Set.disjoint_left.1 huv hx (hf hx')
  have h_fst {f g : α →₀ M} (hf : ↑f.support ⊆ s) (hg : ↑g.support ⊆ t) :
      (f + g).filter (· ∈ s) = f := by
    rw [filter_add, h_filter_eq_self hf, h_filter_eq_zero h hg, add_zero]
  have h_snd {f g : α →₀ M} (hf : ↑f.support ⊆ s) (hg : ↑g.support ⊆ t) :
      (f + g).filter (· ∈ t) = g := by
    rw [filter_add, h_filter_eq_zero h.symm hf, h_filter_eq_self hg, zero_add]
  show Set.InjOn (fun p : (α →₀ M) × (α →₀ M) => p.1 + p.2) {p | ↑p.1.support ⊆ s ∧ ↑p.2.support ⊆ t}
  rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨c, d⟩ ⟨hc, hd⟩ (he : a + b = c + d)
  exact Prod.ext (by rw [← h_fst ha hb, he, h_fst hc hd]) (by rw [← h_snd ha hb, he, h_snd hc hd])

open _root_.Finsupp in
/-- Along an injective map, `Finsupp.mapDomain` is the extension by zero.
(Tau Ceti: `Finsupp.coe_mapDomain_eq_extend`) -/
theorem Finsupp.coe_mapDomain_eq_extend {α β M : Type*} [AddCommMonoid M]
    {e : α → β} (he : Function.Injective e) (x : α →₀ M) :
    (mapDomain e x : β → M) = Function.extend e x 0 := by
  classical
  have h_of_mem_range (j : β) (hj : j ∈ Set.range e) : (mapDomain e x) j = Function.extend e (⇑x) 0 j := by
    obtain ⟨i, rfl⟩ := hj
    simp [he]
  have h_of_notMem_range (j : β) (hj : j ∉ Set.range e) : (mapDomain e x) j = Function.extend e (⇑x) 0 j := by
    simp [mapDomain_of_notMem_range _ _ hj, Function.extend_apply' _ _ _ hj]
  show (mapDomain e x : β → M) = Function.extend e x 0
  funext j
  by_cases hj : j ∈ Set.range e
  · exact h_of_mem_range j hj
  · exact h_of_notMem_range j hj

open _root_.Finsupp in
/-- A function supported in `s` is the image of its restriction to `s`.
(Tau Ceti: `Finsupp.mapDomain_subtypeDomain_subtype`) -/
theorem Finsupp.mapDomain_val_subtypeDomain {α M : Type*} [AddCommMonoid M] {s : Set α} {f : α →₀ M}
    (hf : ↑f.support ⊆ s) : (f.subtypeDomain (· ∈ s)).mapDomain Subtype.val = f := by
  classical
  have h_extendDomain := extendDomain_subtypeDomain f (P := (· ∈ s)) fun _ ha => hf ha
  show (f.subtypeDomain (· ∈ s)).mapDomain Subtype.val = f
  rwa [extendDomain_eq_embDomain_subtype, embDomain_eq_mapDomain] at h_extendDomain

open _root_.Finsupp in
/-- Restricting to a subtype commutes with `Finsupp.mapDomain`.
(Tau Ceti: `Finsupp.mapDomain_subtypeDomain`) -/
theorem Finsupp.mapDomain_subtypeDomain {α β M : Type*} [AddCommMonoid M] {p : α → Prop} {q : β → Prop}
    {f : α → β} (hf : ∀ a, q (f a) ↔ p a) (c : α →₀ M) :
    mapDomain (Subtype.map f fun a => (hf a).2) (c.subtypeDomain p) =
      (mapDomain f c).subtypeDomain q := by
  classical
  have h_zero :
      mapDomain (Subtype.map f fun a => (hf a).mpr) (subtypeDomain p (0 : α →₀ M)) =
        subtypeDomain q (mapDomain f (0 : α →₀ M)) := by
    simp
  have h_add (c d : α →₀ M)
      (hc : mapDomain (Subtype.map f fun a => (hf a).mpr) (subtypeDomain p c) = subtypeDomain q (mapDomain f c))
      (hd : mapDomain (Subtype.map f fun a => (hf a).mpr) (subtypeDomain p d) = subtypeDomain q (mapDomain f d)) :
      mapDomain (Subtype.map f fun a => (hf a).mpr) (subtypeDomain p (c + d)) = subtypeDomain q (mapDomain f (c + d)) := by
    simp [mapDomain_add, hc, hd]
  have h_subtypeDomain_single (a : α) (m : M) (ha : p a) : (single a m).subtypeDomain p = single ⟨a, ha⟩ m := by
    ext
    simp [single_apply, Subtype.ext_iff]
  have h_single_apply (a : α) (m : M) (b : β) (hb : q b) (ha : p a) :
      (mapDomain (Subtype.map f fun a => (hf a).mpr) (subtypeDomain p (single a m))) ⟨b, hb⟩ =
        (subtypeDomain q (mapDomain f (single a m))) ⟨b, hb⟩ := by
    simp [h_subtypeDomain_single a m ha, single_apply, Subtype.ext_iff, Subtype.map]
  have h_subtypeDomain_single_of_not (a : α) (m : M) (ha : ¬p a) : (single a m).subtypeDomain p = 0 := by
    ext ⟨x, hx⟩
    simp [show a ≠ x by rintro rfl; exact ha hx]
  have h_single_apply_of_not (a : α) (m : M) (b : β) (hb : q b) (ha : ¬p a) :
      (mapDomain (Subtype.map f fun a => (hf a).mpr) (subtypeDomain p (single a m))) ⟨b, hb⟩ =
        (subtypeDomain q (mapDomain f (single a m))) ⟨b, hb⟩ := by
    simp [h_subtypeDomain_single_of_not a m ha, show f a ≠ b by rintro rfl; exact ha ((hf a).1 hb)]
  have h_single (a : α) (m : M) :
      mapDomain (Subtype.map f fun a => (hf a).mpr) (subtypeDomain p (single a m)) =
        subtypeDomain q (mapDomain f (single a m)) := by
    ext ⟨b, hb⟩
    by_cases ha : p a
    · exact h_single_apply a m b hb ha
    · exact h_single_apply_of_not a m b hb ha
  show mapDomain (Subtype.map f fun a => (hf a).mpr) (subtypeDomain p c) = subtypeDomain q (mapDomain f c)
  induction c using induction_linear with
  | zero => exact h_zero
  | add c d hc hd => exact h_add c d hc hd
  | single a m => exact h_single a m

open _root_.Finsupp in
/-- A function is the sum of its parts below `i`, at `i` and above `i`.
(Tau Ceti: `Finsupp.filter_lt_add_single_add_filter_gt`) -/
theorem Finsupp.filter_lt_add_single_add_filter_gt {ι : Type*} [LinearOrder ι] {M : Type*} [AddZeroClass M] (f : ι →₀ M) (i : ι) :
    f.filter (· < i) + single i (f i) + f.filter (i < ·) = f := by
  have h_apply_of_lt (j : ι) (hj : j < i) : (filter (fun x => x < i) f + single i (f i) + filter (fun x => i < x) f) j = f j := by
    simp [hj, hj.not_gt, single_eq_of_ne hj.ne]
  have h_apply_self (j : ι) : (filter (fun x => x < j) f + single j (f j) + filter (fun x => j < x) f) j = f j := by
    simp
  have h_apply_of_gt (j : ι) (hj : i < j) : (filter (fun x => x < i) f + single i (f i) + filter (fun x => i < x) f) j = f j := by
    simp [hj, hj.not_gt, single_eq_of_ne hj.ne']
  show f.filter (· < i) + single i (f i) + f.filter (i < ·) = f
  ext j
  rcases lt_trichotomy j i with hj | rfl | hj
  · exact h_apply_of_lt j hj
  · exact h_apply_self j
  · exact h_apply_of_gt j hj

open _root_.Finsupp in
/-- `Finsupp.sumElim` is injective in both arguments.
(Tau Ceti: `Finsupp.sumElim_inj`) -/
theorem Finsupp.sumElim_inj {α β γ : Type*} [Zero γ] {a a' : α →₀ γ} {b b' : β →₀ γ} :
    a.sumElim b = a'.sumElim b' ↔ a = a' ∧ b = b' := by
  simpa only [sumFinsuppEquivProdFinsupp_symm_apply] using
    (sumFinsuppEquivProdFinsupp.symm.injective.eq_iff
      (a := (a, b)) (b := (a', b'))).trans Prod.ext_iff

end Paclib
