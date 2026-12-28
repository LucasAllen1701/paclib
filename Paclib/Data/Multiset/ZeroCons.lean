/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Multiset.ZeroCons`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Multiset in
/-- Related multisets are families indexed by the same `Fin n`, related entry by entry.
(Tau Ceti: `Multiset.rel_iff_exists_fin`) -/
theorem Multiset.rel_iff_exists {α β : Type*} {r : α → β → Prop} {s : Multiset α} {t : Multiset β} :
    Rel r s t ↔ ∃ (n : ℕ) (a : Fin n → α) (b : Fin n → β),
      s = Finset.univ.val.map a ∧ t = Finset.univ.val.map b ∧ ∀ i, r (a i) (b i) := by
  have h_zero : ∃ (n : ℕ) (a : Fin n → α) (b : Fin n → β),
      (0 : Multiset α) = map a Finset.univ.val ∧ (0 : Multiset β) = map b Finset.univ.val ∧ ∀ i, r (a i) (b i) :=
    ⟨0, Fin.elim0, Fin.elim0, by simp, by simp, fun i => i.elim0⟩
  have h_cons (x : α) (y : β) (s : Multiset α) (t : Multiset β) (hxy : r x y)
      (ih : ∃ (n : ℕ) (a : Fin n → α) (b : Fin n → β), s = map a Finset.univ.val ∧ t = map b Finset.univ.val ∧ ∀ i, r (a i) (b i)) :
      ∃ (n : ℕ) (a : Fin n → α) (b : Fin n → β),
        x ::ₘ s = map a Finset.univ.val ∧ y ::ₘ t = map b Finset.univ.val ∧ ∀ i, r (a i) (b i) := by
    obtain ⟨n, a, b, rfl, rfl, hab⟩ := ih
    exact ⟨n + 1, Fin.cons x a, Fin.cons y b, by simp [List.ofFn_succ], by simp [List.ofFn_succ], Fin.cases hxy hab⟩
  have h_exists (h : Multiset.Rel r s t) :
      ∃ n a b, s = map a Finset.univ.val ∧ t = map b Finset.univ.val ∧ ∀ (i : Fin n), r (a i) (b i) := by
    induction h with
    | zero => exact h_zero
    | @cons x y s t hxy _ ih => exact h_cons x y s t hxy ih
  have h_rel (n : ℕ) (a : Fin n → α) (b : Fin n → β) (hs : s = map a Finset.univ.val) (ht : t = map b Finset.univ.val)
      (hab : ∀ (i : Fin n), r (a i) (b i)) : Multiset.Rel r s t := by
    subst hs ht
    exact rel_map.2 (rel_refl_of_refl_on fun i _ => hab i)
  show Rel r s t ↔
      ∃ (n : ℕ) (a : Fin n → α) (b : Fin n → β), s = Finset.univ.val.map a ∧ t = Finset.univ.val.map b ∧ ∀ i, r (a i) (b i)
  refine ⟨fun h => ?_, fun ⟨n, a, b, hs, ht, hab⟩ => ?_⟩
  · exact h_exists h
  · exact h_rel n a b hs ht hab

open _root_.Multiset in
/-- (Tau Ceti: `Multiset.Rel.comp`) -/
theorem Multiset.Rel.comp {α β : Type*} {r : α → β → Prop} {γ : Type*} {r' : β → γ → Prop} {s : Multiset α} {t : Multiset β}
    {u : Multiset γ} (h₁ : Rel r s t) (h₂ : Rel r' t u) : Rel (Relation.Comp r r') s u := by
  have h_zero (s : Multiset α) (u : Multiset γ) (h₁ : Rel r s 0) (h₂ : Rel r' 0 u) : Rel (Relation.Comp r r') s u := by
    rw [rel_zero_right.1 h₁, rel_zero_left.1 h₂, rel_zero_left]
  have h_cons (x : β) (t : Multiset β)
      (ih : ∀ {s : Multiset α} {u : Multiset γ}, Multiset.Rel r s t → Multiset.Rel r' t u → Multiset.Rel (Relation.Comp r r') s u)
      (s : Multiset α) (u : Multiset γ) (h₁ : Rel r s (x ::ₘ t)) (h₂ : Rel r' (x ::ₘ t) u) : Rel (Relation.Comp r r') s u := by
    obtain ⟨a, as, ha, has, rfl⟩ := rel_cons_right.1 h₁
    obtain ⟨b, bs, hb, hbs, rfl⟩ := rel_cons_left.1 h₂
    exact (ih has hbs).cons ⟨x, ha, hb⟩
  show Rel (Relation.Comp r r') s u
  induction t using Multiset.induction_on generalizing s u with
  | empty => exact h_zero s u h₁ h₂
  | cons x t ih => exact h_cons x t ih s u h₁ h₂

end Paclib
