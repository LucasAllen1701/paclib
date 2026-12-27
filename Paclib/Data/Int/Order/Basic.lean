/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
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
    (ha : f a ≤ t) (hb : t ≤ f b) : ∃ c ∈ Set.Icc a b, f c = t := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, ⟨le_rfl, le_rfl⟩, ha.antisymm hb⟩
  | succ b hab ih =>
    exact (le_or_gt t (f b)).elim (fun h => (ih h).imp fun _ hc => ⟨⟨hc.1.1, hc.1.2.trans b.le_succ⟩, hc.2⟩)
      fun h => ⟨b + 1, ⟨hab.trans b.le_succ, le_rfl⟩, ((hf b).trans (Int.add_one_le_of_lt h)).antisymm hb⟩

end Paclib
