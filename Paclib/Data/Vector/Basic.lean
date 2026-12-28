/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Vector.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Vector.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.List.Vector in
/-- (Tau Ceti: `List.Vector.toList_eq_cons_iff`) -/
theorem List.Vector.toList_eq_cons_iff {α : Type*} {n : ℕ} {v : List.Vector α (n + 1)} {a : α} {l : List α} :
    v.toList = a :: l ↔ v.head = a ∧ v.tail.toList = l := by
  conv_lhs => rw [← cons_head_tail v, toList_cons]
  exact List.cons_eq_cons

end Paclib
