/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Interval.Set.Defs`

## Found by the antiunifier

The lemmas marked "A4" are general forms of statements that repeat in Tao's measure theory companion
(`docs/A4.md`, `docs/exact-rule.md`).
-/

namespace Paclib

/-- (A4: `mem_Ico_zero_one`) -/
theorem Set.mem_Ico_of_mem_Icc_of_lt {α : Type*} [Preorder α] {a b x : α} (h : x ∈ Set.Icc a b) (hx : x < b) :
    x ∈ Set.Ico a b := ⟨h.1, hx⟩

end Paclib
