/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.
-/
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Squarefree`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `Nat.squarefree_infinite`) -/
theorem Nat.infinite_setOf_squarefree : {n : ℕ | Squarefree n}.Infinite :=
  Nat.infinite_setOfPred_prime.mono fun _ hp => (Nat.prime_iff.1 hp).squarefree

end Paclib
