/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Order.Filter.AtTopBot.Tendsto`.
-/

namespace Paclib

open _root_.Real Filter

/-- A parameter that is at least a fixed root of `n` tends to infinity. (crypto-notes:
`Cryptography.tendsto_of_le_pow`) -/
theorem tendsto_of_le_pow {k : ℕ → ℕ} {c : ℕ} (h : ∀ᶠ n in atTop, n ≤ k n ^ c) : Tendsto k atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [h, eventually_gt_atTop (b ^ c)] with n le lt
  exact (lt_of_pow_lt_pow_left' c (lt.trans_le le)).le

end Paclib
