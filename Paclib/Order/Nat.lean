/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Order.Nat
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Nat`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `Nat.find_of_isLeast`) -/
theorem IsLeast.nat_find {p : ℕ → Prop} [DecidablePred p] {n : ℕ} (h : IsLeast {k | p k} n) : Nat.find ⟨n, h.1⟩ = n :=
  (Nat.find_eq_iff _).2 ⟨h.1, fun _ hk hp => (h.2 hp).not_gt hk⟩

end Paclib
