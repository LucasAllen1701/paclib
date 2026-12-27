/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Analysis.Calculus.IteratedDeriv.Defs`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `Complex.iteratedDeriv_polynomial_eval`) -/
theorem Polynomial.iteratedDeriv_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜] (p : Polynomial 𝕜) (n : ℕ) :
    iteratedDeriv n (fun x => p.eval x) = fun x => (Polynomial.derivative^[n] p).eval x := by
  induction n with
  | zero => simp
  | succ n ih => exact iteratedDeriv_succ.trans (by rw [ih, Function.iterate_succ_apply']; exact funext fun x => Polynomial.deriv _)

end Paclib
