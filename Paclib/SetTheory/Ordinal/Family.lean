/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.SetTheory.Ordinal.Family`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

universe u v w

namespace Paclib

/-- (Tau Ceti: `Ordinal.lift_iSup`) -/
theorem Ordinal.lift_iSup {β : Type w} {f : β → _root_.Ordinal.{u}} (hf : BddAbove (Set.range f)) :
    _root_.Ordinal.lift.{v} (⨆ i, f i) = ⨆ i, _root_.Ordinal.lift.{v} (f i) := by
  have h_of_isEmpty [IsEmpty β] : _root_.Ordinal.lift.{v} (⨆ i, f i) = ⨆ i, _root_.Ordinal.lift.{v} (f i) := by
    simp
  show _root_.Ordinal.lift.{v} (⨆ i, f i) = ⨆ i, _root_.Ordinal.lift.{v} (f i)
  rcases isEmpty_or_nonempty β with _ | _
  · exact h_of_isEmpty
  · exact _root_.Ordinal.liftInitialSeg.isNormal.leftOrdContinuous.map_ciSup hf

end Paclib
