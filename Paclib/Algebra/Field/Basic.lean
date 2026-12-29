/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Lemmas marked "crypto-notes" are adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd),
which is dual licensed, MIT or CC0.
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Field.Basic`

## From the crypto-notes library

`docs/crypto-notes.md` says how the lemmas marked "crypto-notes" were chosen.
-/

namespace Paclib

/-- (crypto-notes: `Law.hoeffding_exponent`) -/
theorem sq_div_two_mul_div_four {K : Type*} [Semifield K] [CharZero K] (a b : K) : a ^ 2 / (2 * (b / 4)) = 2 * a ^ 2 / b := by ring

/-- (crypto-notes: `Law.hoeffding_exponent_mul`) -/
theorem two_mul_sq_mul_div_mul {K : Type*} [Semifield K] (n a b : K) : 2 * (n * a) ^ 2 / (n * b) = 2 * n * a ^ 2 / b := by
  field_simp

end Paclib
