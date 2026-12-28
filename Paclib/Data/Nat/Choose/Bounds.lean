/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Choose.Bounds`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Nat _root_.Finset in
/-- There are at least `(k + 1)ⁿ / n!` monomials of degree `k` in `n + 1` variables. (abc-lean:
`Nat.succ_pow_le_factorial_mul_choose`) -/
theorem Nat.add_one_pow_le_factorial_mul_choose (k n : ℕ) :
    (k + 1) ^ n ≤ n.factorial * (k + n).choose n :=
  (Nat.pow_succ_le_ascFactorial _ _).trans_eq (Nat.ascFactorial_eq_factorial_mul_choose _ _)

end Paclib
