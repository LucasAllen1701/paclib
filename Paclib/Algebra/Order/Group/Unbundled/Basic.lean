/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Order.Group.Unbundled.Basic`

## Found by the antiunifier

The lemmas marked "A4" are general forms of statements that repeat in Tao's measure theory companion
(`docs/A4.md`, `docs/exact-rule.md`).
-/

namespace Paclib

/-- (A4: `neg_nonneg_of_neg`) -/
theorem neg_nonneg_of_neg {α : Type*} [AddGroup α] [Preorder α] [AddLeftMono α] {a : α} (h : a < 0) : 0 ≤ -a :=
  Left.nonneg_neg_iff.2 h.le

end Paclib
