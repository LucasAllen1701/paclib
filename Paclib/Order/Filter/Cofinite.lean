/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.
-/
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Filter.Cofinite`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

open _root_.Filter in
/-- (formal-conjectures: `cofinite_eq_atTop`, there also with a successor order) -/
theorem Filter.cofinite_eq_atTop {α : Type*} [LinearOrder α] [LocallyFiniteOrderBot α] [NoMaxOrder α] :
    (cofinite : Filter α) = atTop := by
  have h_cofinite_le : (cofinite : Filter α) ≤ atTop := le_iInf fun a => le_principal_iff.2
    ((Set.finite_Iio a).subset fun b hb => not_le.1 hb)
  show (cofinite : Filter α) = atTop
  exact h_cofinite_le.antisymm atTop_le_cofinite

end Paclib
