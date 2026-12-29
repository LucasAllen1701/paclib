/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.Directed
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Directed`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- A family that is directed downwards has a least member, if its values are in a well-founded order.
(The general form of `Directed.exists_eq_iInf` below) -/
theorem Directed.exists_forall_le {α : Type*} [PartialOrder α] [WellFoundedLT α] {ι : Sort*} [Nonempty ι] {f : ι → α}
    (hf : Directed (· ≥ ·) f) : ∃ i, ∀ j, f i ≤ f j := by
  obtain ⟨a, hmin⟩ := exists_minimal_of_wellFoundedLT (· ∈ Set.range f) (Set.range_nonempty f)
  obtain ⟨i, rfl⟩ := hmin.1
  exact ⟨i, fun j => (hf.directedOn_range.minimal_iff_isLeast.1 hmin).2 ⟨j, rfl⟩⟩

/-- (Tau Ceti: `Directed.exists_eq_iInf`) -/
theorem Directed.exists_eq_iInf {α : Type*} [PartialOrder α] [OrderInfSet α] [WellFoundedLT α]
    {ι : Sort*} [Nonempty ι] {f : ι → α} (hf : Directed (· ≥ ·) f) : ∃ i, f i = ⨅ j, f j :=
  (Directed.exists_forall_le hf).imp fun i hi =>
    (IsLeast.isGLB (s := Set.range f) (a := f i) ⟨⟨i, rfl⟩, Set.forall_mem_range.2 hi⟩).iInf_eq.symm

end Paclib
