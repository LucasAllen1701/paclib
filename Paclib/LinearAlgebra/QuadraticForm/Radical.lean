/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.LinearAlgebra.QuadraticForm.Radical`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `Anisotropic.radical_eq_bot`) -/
theorem QuadraticMap.Anisotropic.radical_eq_bot {R M P : Type*} [AddCommGroup M] [AddCommGroup P] [CommRing R] [Module R M]
    [Module R P] {Q : QuadraticMap R M P} (hQ : Q.Anisotropic) : Q.radical = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun m hm => hQ m (QuadraticMap.mem_radical_iff'.1 hm).1

/-- (formal-conjectures: `Anisotropic.nondegenerate`, there over a field) -/
theorem QuadraticMap.Anisotropic.nondegenerate {R M P : Type*} [AddCommGroup M] [AddCommGroup P] [CommRing R] [Module R M]
    [Module R P] [Invertible (2 : R)] {Q : QuadraticMap R M P} (hQ : Q.Anisotropic) : Q.Nondegenerate :=
  QuadraticMap.nondegenerate_iff_radical_eq_bot.2 (QuadraticMap.Anisotropic.radical_eq_bot hQ)

end Paclib
