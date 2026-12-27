/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2026 Fabrizio Montesi, PolyFun Contributors.
-/
import Mathlib.Data.PFunctor.Univariate.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.PFunctor.Univariate.Basic`

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (CSLib: `PFunctor.ext`) -/
theorem PFunctor.ext {P Q : PFunctor} (h : P.A = Q.A) (h' : ∀ a, P.B a = Q.B (h ▸ a)) : P = Q := by
  have h_mk {A A' : Type _} {B : A → Type _} {B' : A' → Type _} (h : A = A') (h' : ∀ a, B a = B' (h ▸ a)) :
      PFunctor.mk A B = ⟨A', B'⟩ := by subst h; exact congrArg _ (funext h')
  show P = Q
  exact h_mk h h'

end Paclib
