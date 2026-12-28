/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.SupIndep
import Mathlib.Order.ModularLattice
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.SupIndep`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (Tau Ceti: `Finset.SupIndep.isCompl_sup_erase`) -/
theorem Finset.SupIndep.isCompl_sup_erase {ι L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq ι] {s : Finset ι} {f : ι → L} (hind : s.SupIndep f) (htop : s.sup f = ⊤)
    {i : ι} (hi : i ∈ s) : IsCompl (f i) ((s.erase i).sup f) where
  disjoint := Finset.supIndep_iff_disjoint_erase.1 hind i hi
  codisjoint := codisjoint_iff.2 <| by
    rw [← Finset.sup_insert, Finset.insert_erase hi, htop]

/-- (Tau Ceti: `iSupIndep.isCompl_biSup_ne`) -/
theorem iSupIndep.isCompl_biSup_ne {ι L : Type*} [CompleteLattice L] {f : ι → L}
    (hind : iSupIndep f) (htop : ⨆ i, f i = ⊤) (i : ι) :
    IsCompl (f i) (⨆ j, ⨆ (_ : j ≠ i), f j) where
  disjoint := hind i
  codisjoint := codisjoint_iff.2 <| by
    rw [← iSup_split_single, htop]

/-- (Tau Ceti: `iSupIndep.sum_elim`) -/
theorem iSupIndep.sumElim {ι κ L : Type*} [CompleteLattice L] [IsModularLattice L] {f : ι → L}
    {g : κ → L} (hf : iSupIndep f) (hg : iSupIndep g) (hfg : Disjoint (⨆ i, f i) (⨆ j, g j)) :
    iSupIndep (Sum.elim f g) := by
  have h_disjoint_iSup (i : ι) : Disjoint (f i) ((⨆ i_1, ⨆ (_ : ¬i_1 = i), f i_1) ⊔ ⨆ j, g j) := by
    refine (hf i).disjoint_sup_right_of_disjoint_sup_left (hfg.mono_left ?_)
    exact sup_le (le_iSup f i) (iSup₂_le fun i' _ => le_iSup f i')
  have h_disjoint (j : κ) : Disjoint (g j) ((⨆ i, f i) ⊔ ⨆ j_1, ⨆ (_ : ¬j_1 = j), g j_1) := by
    rw [sup_comm]
    refine (hg j).disjoint_sup_right_of_disjoint_sup_left (hfg.symm.mono_left ?_)
    exact sup_le (le_iSup g j) (iSup₂_le fun j' _ => le_iSup g j')
  show iSupIndep (Sum.elim f g)
  rw [iSupIndep_def]
  rintro (i | j) <;> simp only [iSup_sum, Sum.elim_inl, Sum.elim_inr, ne_eq, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, not_false_eq_true, iSup_pos]
  · exact h_disjoint_iSup i
  · exact h_disjoint j

end Paclib
