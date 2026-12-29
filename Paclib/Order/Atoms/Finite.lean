/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.Atoms.Finite
import Mathlib.Order.SupIndep
import Mathlib.Order.ModularLattice
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Atoms.Finite`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- Every element is the supremum of a finite independent set of atoms.
(Tau Ceti: `exists_finset_isAtom_sup_eq`) -/
theorem exists_finset_isAtom_sup_eq {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L] [ComplementedLattice L] [WellFoundedLT L] (x : L) :
    ∃ s : Finset L, (∀ a ∈ s, IsAtom a) ∧ s.SupIndep id ∧ s.sup id = x := by
  classical
  have hdisj (x a b : L) (hb : IsCompl a b) : Disjoint a (b ⊓ x) := hb.disjoint.mono_right inf_le_left
  have hlt (x a : L) (ha : IsAtom a) (hax : a ≤ x) (b : L) (hb : IsCompl a b) : b ⊓ x < x :=
    inf_le_right.lt_of_ne fun h => ha.1 <| (hdisj x a b hb).eq_bot_of_le <| hax.trans h.ge
  have h_exists_forall (x a : L) (ha : IsAtom a) (hax : a ≤ x) (b : L) (hb : IsCompl a b) (s : Finset L) (hatom : ∀ a ∈ s, IsAtom a)
      (hindep : s.SupIndep id) (hssup : s.sup id = b ⊓ x) :
      ∃ s : Finset L, (∀ a ∈ s, IsAtom a) ∧ s.SupIndep id ∧ s.sup id = x := by
    refine ⟨insert a s, (Finset.forall_mem_insert _ _ _).2 ⟨ha, hatom⟩,
      hindep.insert (hssup ▸ hdisj x a b hb), ?_⟩
    simp [hssup, ← sup_inf_assoc_of_le _ hax, hb.sup_eq_top]
  have h_exists_forall_isAtom (x : L) (ih : ∀ y < x, ∃ (s : Finset L), (∀ a ∈ s, IsAtom a) ∧ s.SupIndep id ∧ s.sup id = y) (a : L) (ha : IsAtom a)
      (hax : a ≤ x) (b : L) (hb : IsCompl a b) : ∃ s : Finset L, (∀ a ∈ s, IsAtom a) ∧ s.SupIndep id ∧ s.sup id = x := by
    obtain ⟨s, hatom, hindep, hssup⟩ := ih _ (hlt x a ha hax b hb)
    exact h_exists_forall x a ha hax b hb s hatom hindep hssup
  have h_exists_bot : ∃ s : Finset L, (∀ a ∈ s, IsAtom a) ∧ s.SupIndep id ∧ s.sup id = ⊥ := ⟨∅, by simp⟩
  have h_of_forall_lt (x : L) (ih : ∀ y < x, ∃ (s : Finset L), (∀ a ∈ s, IsAtom a) ∧ s.SupIndep id ∧ s.sup id = y) :
      ∃ s : Finset L, (∀ a ∈ s, IsAtom a) ∧ s.SupIndep id ∧ s.sup id = x := by
    obtain rfl | ⟨a, ha, hax⟩ := eq_bot_or_exists_atom_le x
    · exact h_exists_bot
    obtain ⟨b, hb⟩ := exists_isCompl a
    exact h_exists_forall_isAtom x ih a ha hax b hb
  show ∃ s : Finset L, (∀ a ∈ s, IsAtom a) ∧ s.SupIndep id ∧ s.sup id = x
  induction x using WellFoundedLT.induction with
  | ind x ih => exact h_of_forall_lt x ih

/-- When finitely many atoms have supremum `⊤`, every element has a complement that is a supremum of some of them.
(Tau Ceti: `exists_isCompl_finset_sup_of_isAtom`, there for a family over a finite type) -/
theorem exists_isCompl_finset_sup_of_isAtom {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {ι : Type*} {s : Finset ι} {N : ι → α}
    (hN : ∀ i ∈ s, IsAtom (N i)) (htop : s.sup N = ⊤) (x : α) :
    ∃ t ⊆ s, IsCompl x (t.sup N) := by
  classical
  have h_disjoint_insert {t : Finset ι} {j : ι} (hj : j ∈ s) (ht : Disjoint x (t.sup N)) (hjt : ¬N j ≤ x ⊔ t.sup N) :
      Disjoint x ((insert j t).sup N) := by
    rw [Finset.sup_insert, sup_comm]
    exact ht.disjoint_sup_right_of_disjoint_sup_left ((hN j hj).not_le_iff_disjoint.1 hjt).symm
  have h_card_lt {t : Finset ι} {j : ι} (hj : ¬N j ≤ x ⊔ t.sup N) : t.card < (insert j t).card :=
    Finset.card_lt_card (Finset.ssubset_insert fun h => hj (le_sup_of_le_right (Finset.le_sup h)))
  have h_le {t : Finset ι} (hts : t ⊆ s) (ht : Disjoint x (t.sup N)) (hmax : ∀ u ⊆ s, Disjoint x (u.sup N) → u.card ≤ t.card)
      (j : ι) (hj : j ∈ s) : N j ≤ x ⊔ t.sup N := by
    by_contra hjt
    exact (h_card_lt hjt).not_ge (hmax _ (Finset.insert_subset hj hts) (h_disjoint_insert hj ht hjt))
  have h_isCompl {t : Finset ι} (hts : t ⊆ s) (ht : Disjoint x (t.sup N)) (hmax : ∀ u ⊆ s, Disjoint x (u.sup N) → u.card ≤ t.card) :
      IsCompl x (t.sup N) :=
    ⟨ht, codisjoint_iff.2 (top_le_iff.1 (htop.ge.trans (Finset.sup_le (h_le hts ht hmax))))⟩
  have h_exists_max : ∃ t ⊆ s, Disjoint x (t.sup N) ∧ ∀ u ⊆ s, Disjoint x (u.sup N) → u.card ≤ t.card := by
    simpa [and_assoc] using (s.powerset.filter fun t : Finset ι => Disjoint x (t.sup N)).exists_max_image Finset.card ⟨∅, by simp⟩
  show ∃ t ⊆ s, IsCompl x (t.sup N)
  obtain ⟨t, hts, ht, hmax⟩ := h_exists_max
  exact ⟨t, hts, h_isCompl hts ht hmax⟩

end Paclib
