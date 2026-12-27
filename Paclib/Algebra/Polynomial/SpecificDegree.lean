/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Polynomial.SpecificDegree`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

open _root_.Polynomial in
/-- (formal-conjectures: `irreducible_X_sq_add_C_of_pos`) -/
theorem Polynomial.irreducible_X_sq_add_C_of_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a : K}
    (ha : 0 < a) : Irreducible (X ^ 2 + C a) :=
  irreducible_of_degree_le_three_of_not_isRoot (by simp) fun x hx =>
    (add_pos_of_nonneg_of_pos (sq_nonneg x) ha).ne' (by simpa using hx)

end Paclib
