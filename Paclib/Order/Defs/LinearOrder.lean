/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Defs.LinearOrder`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- A family with a triangular matrix of values, not zero on the diagonal, is injective.
(Tau Ceti: `Function.Injective.of_triangular`) -/
theorem Function.Injective.of_triangular {ι κ M N : Type*} [LinearOrder ι] [Zero N]
    {f : κ → M → N} {z : ι → M} {π : ι → κ} (h₀ : ∀ i j, i < j → f (π i) (z j) = 0)
    (hp : ∀ j, f (π j) (z j) ≠ 0) : Function.Injective π := by
  intro i j hij
  have h_not_lt : ¬i < j := fun h => hp j (hij ▸ h₀ i j h)
  have h_not_gt : ¬j < i := fun h => hp i (hij.symm ▸ h₀ j i h)
  show i = j
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact h_not_lt h
  · exact h_not_gt h

end Paclib
