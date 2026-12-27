/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Data.Bool.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Bool.Basic`

## Found by the antiunifier

The lemmas marked "A4" are general forms of statements that repeat in Tao's measure theory companion
(`docs/A4.md`, `docs/exact-rule.md`).
-/

namespace Paclib

/-- (A4: `notMem_mk_sub_of_testBit_eq_false`) -/
theorem Bool.not_of_eq_true_iff_of_eq_false {b : Bool} {p : Prop} (h : b = true ↔ p) (hb : b = false) : ¬p :=
  fun hp => Bool.false_ne_true (hb.symm.trans (h.2 hp))

end Paclib
