/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finsupp.Fin
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finsupp.Fin`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finsupp in
/-- `Finsupp.cons` is additive in both arguments together.
(Tau Ceti: `Finsupp.cons_add_cons`) -/
theorem Finsupp.cons_add_cons {n : ℕ} {M : Type*} [AddZeroClass M] (x y : M) (s t : Fin n →₀ M) :
    cons x s + cons y t = cons (x + y) (s + t) := by
  ext i
  cases i using Fin.cases <;> simp

end Paclib
