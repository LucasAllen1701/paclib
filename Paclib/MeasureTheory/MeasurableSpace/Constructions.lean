/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.MeasureTheory.MeasurableSpace.Constructions`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- The quotient by an equivalence relation with measurable classes has measurable singletons.
(Tau Ceti: `Setoid.measurableSingletonClass_quotient`) -/
theorem Setoid.measurableSingletonClass_quotient {α : Type*} [MeasurableSpace α] {E : Setoid α} (hE : ∀ x, MeasurableSet {y | E x y}) :
    MeasurableSingletonClass (Quotient E) := by
  have h_preimage_eq (x : α) : (Quotient.mk'' : α → Quotient E) ⁻¹' {Quotient.mk E x} = {y | E x y} :=
    Set.ext fun y => ⟨fun h => E.symm (Quotient.exact h), fun h => Quotient.sound (E.symm h)⟩
  have h_measurableSet (q : Quotient E) : MeasurableSet {q} :=
    Quotient.inductionOn q fun x => measurableSet_quotient.2 ((h_preimage_eq x).symm ▸ hE x)
  show MeasurableSingletonClass (Quotient E)
  exact ⟨h_measurableSet⟩

end Paclib
