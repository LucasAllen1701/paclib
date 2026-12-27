/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Paclib.Algebra.Group.Nat.Defs

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas`.
-/

namespace Paclib

/-- If `t` is large, then so is its integer `k`-th root `u`, and `u ^ k ≤ t ≤ u ^ (2 * k)` holds. (crypto-notes:
`Complexity.nthRoot_bounds`) -/
theorem Nat.nthRoot_bounds {k u₀ t : ℕ} (hk : 0 < k) (ht : (u₀ + 2) ^ k ≤ t) :
    u₀ ≤ k.nthRoot t ∧ k.nthRoot t ^ k ≤ t ∧ t ≤ k.nthRoot t ^ (2 * k) := by
  have h_add_two_le := (Nat.le_nthRoot_iff hk.ne').2 ht
  show u₀ ≤ k.nthRoot t ∧ k.nthRoot t ^ k ≤ t ∧ t ≤ k.nthRoot t ^ (2 * k)
  exact ⟨by omega, Nat.pow_nthRoot_le (.inl hk.ne'),
    (Nat.lt_pow_nthRoot_add_one hk.ne' t).le.trans (Nat.pow_le_pow_mul (by nlinarith) k)⟩

end Paclib
