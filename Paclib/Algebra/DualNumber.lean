/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.DualNumber`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Polynomial _root_.TrivSqZeroExt _root_.DualNumber in
/-- Taylor's formula in the dual numbers: `p(a + ε c) = p(a) + p'(a) ε c` for a dual number `a`.
(abc-lean: `Polynomial.eval_add_inr`) -/
theorem Polynomial.eval_add_inr {A : Type*} [CommSemiring A] (p : A[ε][X]) (a : A[ε]) (c : A) :
    p.eval (a + inr c) = p.eval a + p.derivative.eval a * inr c :=
  eval_add_of_sq_eq_zero p a _ (by rw [sq, inr_mul_inr])

end Paclib
