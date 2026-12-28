/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Logic.Equiv.PartialEquiv`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.PartialEquiv in
/-- (Tau Ceti: `PartialEquiv.image_trans_source_inter`) -/
theorem PartialEquiv.image_trans_source_trans_inter {α β γ : Type*} (e : PartialEquiv α β) (e' : PartialEquiv β γ) (s : Set α) :
    (e.trans e') '' ((e.trans e').source ∩ s) = e' '' (e'.source ∩ e '' (e.source ∩ s)) := by
  rw [(e.trans e').image_source_inter_eq', e'.image_source_inter_eq', e.image_source_inter_eq',
    trans_target, coe_trans_symm, Set.preimage_comp, Set.preimage_inter, Set.inter_assoc]

open _root_.PartialEquiv in
/-- (Tau Ceti: `PartialEquiv.image_restr_source_inter`) -/
theorem PartialEquiv.image_restr_source_inter {α β : Type*} (e : PartialEquiv α β) (u s : Set α) :
    (e.restr u) '' ((e.restr u).source ∩ s) = (e.restr u).target ∩ e '' (e.source ∩ s) := by
  rw [(e.restr u).image_source_inter_eq', e.image_source_inter_eq', restr_target, restr_coe_symm,
    ← Set.inter_inter_distrib_left, Set.inter_assoc]

end Paclib
