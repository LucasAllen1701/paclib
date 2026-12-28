/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Matrix.Mul`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `Matrix.GeneralLinearGroup.map_re_mul`, there for square matrices) -/
theorem Matrix.mul_map_re {l m n : Type*} [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    (A * B).map Complex.re = A.map Complex.re * B.map Complex.re - A.map Complex.im * B.map Complex.im := by
  ext; simp [Matrix.mul_apply, Finset.sum_sub_distrib]

/-- (formal-conjectures: `Matrix.GeneralLinearGroup.map_im_mul`, there for square matrices) -/
theorem Matrix.mul_map_im {l m n : Type*} [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    (A * B).map Complex.im = A.map Complex.re * B.map Complex.im + A.map Complex.im * B.map Complex.re := by
  ext; simp [Matrix.mul_apply, Finset.sum_add_distrib]

/-- (Tau Ceti: a step of `Matrix.fromBlocks_one_sub_mul_self_of_mul_eq` and of
`Matrix.fromBlocks_one_sub_mul_fromBlocks_mul_fromBlocks_one_sub_of_mul_eq`) -/
theorem Matrix.isIdempotentElem_of_mul_eq {m n R : Type*} [Fintype m] [Fintype n] [NonUnitalSemiring R] {a : Matrix m n R} {b : Matrix n m R} {e : Matrix m m R}
    (hab : a * b = e) (hbe : b * e = b) : IsIdempotentElem e := by
  show e * e = e
  nth_rw 1 [← hab]
  rw [Matrix.mul_assoc, hbe, hab]

end Paclib
