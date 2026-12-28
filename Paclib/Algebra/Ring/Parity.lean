/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Ring.Parity`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- On an even cycle, the alternating sign changes at every step, also from the last index to `0`.
(Tau Ceti: `neg_one_pow_val_add_one`) -/
theorem Fin.neg_one_pow_val_add_one {M : Type*} [Monoid M] [HasDistribNeg M] {n : ℕ} [NeZero n]
    (hn : Even n) (i : Fin n) : (-1 : M) ^ ((i + 1 : Fin n) : ℕ) = -(-1 : M) ^ (i : ℕ) := by
  have h_val : ((i + 1 : Fin n) : ℕ) = (i.val + 1) % n := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have h_of_lt (h : i.val + 1 < n) : (-1 : M) ^ ((i.val + 1) % n) = -(-1 : M) ^ (i : ℕ) := by
    rw [Nat.mod_eq_of_lt h, pow_succ, mul_neg_one]
  have h_eq (h : n ≤ i.val + 1) : i.val + 1 = n := le_antisymm i.isLt h
  have h_odd (h : n ≤ i.val + 1) : Odd i.val := Nat.not_even_iff_odd.1 (Nat.even_add_one.1 (by rwa [h_eq h]))
  have h_of_le (h : n ≤ i.val + 1) : (-1 : M) ^ ((i.val + 1) % n) = -(-1 : M) ^ (i : ℕ) := by
    rw [h_eq h, Nat.mod_self, pow_zero, (h_odd h).neg_one_pow, neg_neg]
  show (-1 : M) ^ ((i + 1 : Fin n) : ℕ) = -(-1 : M) ^ (i : ℕ)
  rw [h_val]
  rcases Nat.lt_or_ge (i.val + 1) n with h | h
  · exact h_of_lt h
  · exact h_of_le h

end Paclib
