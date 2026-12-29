/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.RingTheory.Algebraic.Cardinality`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Subfield _root_.Cardinal in
/-- A countable set generates a countable subfield. (abc-lean: `Subfield.countable_closure`) -/
theorem Subfield.countable_closure {L : Type*} [DivisionRing L] {s : Set L} (hs : s.Countable) :
    Countable (closure s) :=
  mk_le_aleph0_iff.1 ((cardinalMk_closure_le_max s).trans (max_le hs.le_aleph0 le_rfl))

open _root_.Algebra _root_.IntermediateField _root_.Set in
/-- A finitely generated extension of a countable field is countable. (abc-lean:
`Algebra.EssFiniteType.countable`) -/
theorem Algebra.EssFiniteType.countable (k L : Type*) [Field k] [Field L] [Algebra k L]
    [Countable k] [EssFiniteType k L] :
    Countable L := by
  have countable_adjoin (s : Finset L) : Countable (IntermediateField.adjoin k (s : Set L)) :=
    Subfield.countable_closure ((countable_range _).union s.countable_toSet)
  have h_of_adjoin_eq_top (s : Finset L) (top : IntermediateField.adjoin k (s : Set L) = ⊤)
      (countable : Countable (IntermediateField.adjoin k (s : Set L))) : Countable L := by
    rwa [top, topEquiv.countable_iff] at countable
  show Countable L
  obtain ⟨s, top⟩ := IntermediateField.fg_top k L
  exact h_of_adjoin_eq_top s top (countable_adjoin s)

end Paclib
