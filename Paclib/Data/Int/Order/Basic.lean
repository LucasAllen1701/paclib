/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Paclib.Data.Nat.SuccPred
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Int.Order.Basic`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- The discrete intermediate value theorem. The steps up are at most `1`; the steps down are free.
(formal-conjectures: `Int.exists_eq_of_natAbs_sub_le_one`, there for steps of at most `1` both ways) -/
theorem Int.exists_mem_Icc_eq {f : ℕ → ℤ} (hf : ∀ n, f (n + 1) ≤ f n + 1) {a b : ℕ} (hab : a ≤ b) {t : ℤ}
    (ha : f a ≤ t) (hb : t ≤ f b) : ∃ c ∈ Set.Icc a b, f c = t :=
  Nat.exists_mem_Icc_eq hab (fun n _ _ => hf n) ha hb

end Paclib
