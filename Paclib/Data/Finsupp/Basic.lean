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
  have keep {u : Set α} {f : α →₀ M} (hf : ↑f.support ⊆ u) : f.filter (· ∈ u) = f :=
    (filter_eq_self_iff _ _).2 fun x hx => hf (mem_support_iff.2 hx)
  have kill {u v : Set α} (huv : Disjoint u v) {f : α →₀ M} (hf : ↑f.support ⊆ v) :
      f.filter (· ∈ u) = 0 :=
    (filter_eq_zero_iff _ _).2 fun x hx => notMem_support_iff.1 fun hx' =>
      Set.disjoint_left.1 huv hx (hf hx')
  have fst {f g : α →₀ M} (hf : ↑f.support ⊆ s) (hg : ↑g.support ⊆ t) :
      (f + g).filter (· ∈ s) = f := by
    rw [filter_add, keep hf, kill h hg, add_zero]
  have snd {f g : α →₀ M} (hf : ↑f.support ⊆ s) (hg : ↑g.support ⊆ t) :
      (f + g).filter (· ∈ t) = g := by
    rw [filter_add, kill h.symm hf, keep hg, zero_add]
  rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨c, d⟩ ⟨hc, hd⟩ (he : a + b = c + d)
  exact Prod.ext (by rw [← fst ha hb, he, fst hc hd]) (by rw [← snd ha hb, he, snd hc hd])

open _root_.Finsupp in
/-- Along an injective map, `Finsupp.mapDomain` is the extension by zero.
(Tau Ceti: `Finsupp.coe_mapDomain_eq_extend`) -/
theorem Finsupp.coe_mapDomain_eq_extend {α β M : Type*} [AddCommMonoid M]
    {e : α → β} (he : Function.Injective e) (x : α →₀ M) :
    (mapDomain e x : β → M) = Function.extend e x 0 := by
  classical
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    simp [he]
  · simp [mapDomain_of_notMem_range _ _ hj, Function.extend_apply' _ _ _ hj]

open _root_.Finsupp in
/-- A function supported in `s` is the image of its restriction to `s`.
(Tau Ceti: `Finsupp.mapDomain_subtypeDomain_subtype`) -/
theorem Finsupp.mapDomain_val_subtypeDomain {α M : Type*} [AddCommMonoid M] {s : Set α} {f : α →₀ M}
    (hf : ↑f.support ⊆ s) : (f.subtypeDomain (· ∈ s)).mapDomain Subtype.val = f := by
  classical
  have h := extendDomain_subtypeDomain f (P := (· ∈ s)) fun _ ha => hf ha
  rwa [extendDomain_eq_embDomain_subtype, embDomain_eq_mapDomain] at h

open _root_.Finsupp in
/-- Restricting to a subtype commutes with `Finsupp.mapDomain`.
(Tau Ceti: `Finsupp.mapDomain_subtypeDomain`) -/
theorem Finsupp.mapDomain_subtypeDomain {α β M : Type*} [AddCommMonoid M] {p : α → Prop} {q : β → Prop}
    {f : α → β} (hf : ∀ a, q (f a) ↔ p a) (c : α →₀ M) :
    mapDomain (Subtype.map f fun a => (hf a).2) (c.subtypeDomain p) =
      (mapDomain f c).subtypeDomain q := by
  classical
  induction c using induction_linear with
  | zero => simp
  | add c d hc hd => simp [mapDomain_add, hc, hd]
  | single a m =>
    ext ⟨b, hb⟩
    by_cases ha : p a
    · have h : (single a m).subtypeDomain p = single ⟨a, ha⟩ m := by
        ext
        simp [single_apply, Subtype.ext_iff]
      simp [h, single_apply, Subtype.ext_iff, Subtype.map]
    · have h : (single a m).subtypeDomain p = 0 := by
        ext ⟨x, hx⟩
        simp [show a ≠ x by rintro rfl; exact ha hx]
      simp [h, show f a ≠ b by rintro rfl; exact ha ((hf a).1 hb)]

open _root_.Finsupp in
/-- A function is the sum of its parts below `i`, at `i` and above `i`.
(Tau Ceti: `Finsupp.filter_lt_add_single_add_filter_gt`) -/
theorem Finsupp.filter_lt_add_single_add_filter_gt {ι : Type*} [LinearOrder ι] {M : Type*} [AddZeroClass M] (f : ι →₀ M) (i : ι) :
    f.filter (· < i) + single i (f i) + f.filter (i < ·) = f := by
  ext j
  rcases lt_trichotomy j i with hj | rfl | hj
  · simp [hj, hj.not_gt, single_eq_of_ne hj.ne]
  · simp
  · simp [hj, hj.not_gt, single_eq_of_ne hj.ne']

open _root_.Finsupp in
/-- `Finsupp.sumElim` is injective in both arguments.
(Tau Ceti: `Finsupp.sumElim_inj`) -/
theorem Finsupp.sumElim_inj {α β γ : Type*} [Zero γ] {a a' : α →₀ γ} {b b' : β →₀ γ} :
    a.sumElim b = a'.sumElim b' ↔ a = a' ∧ b = b' := by
  simpa only [sumFinsuppEquivProdFinsupp_symm_apply] using
    (sumFinsuppEquivProdFinsupp.symm.injective.eq_iff
      (a := (a, b)) (b := (a', b'))).trans Prod.ext_iff

end Paclib
