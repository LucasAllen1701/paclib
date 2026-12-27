/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Prime.Infinite`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `Nat.exists_prime_not_dvd`, there without a lower bound) -/
theorem Nat.exists_prime_ge_not_dvd {n : ℕ} (hn : n ≠ 0) (k : ℕ) : ∃ p ≥ k, p.Prime ∧ ¬p ∣ n := by
  obtain ⟨p, hp, h_prime⟩ := (n + 1 + k).exists_infinite_primes
  exact ⟨p, by omega, h_prime, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩

end Paclib
