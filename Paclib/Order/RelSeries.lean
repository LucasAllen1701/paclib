/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2026 Aviv Bar Natan.
-/
import Mathlib.Order.RelSeries
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.RelSeries`

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (CSLib: `RelSeries.exists_of_mem_map`) -/
theorem RelSeries.mem_map {α β : Type*} {r : SetRel α α} {s : SetRel β β} {p : RelSeries r} {f : r.Hom s} {b : β} :
    b ∈ p.map f ↔ ∃ a ∈ p, f a = b :=
  ⟨fun ⟨i, hi⟩ => ⟨p i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, hi⟩, hb⟩ => ⟨i, hb ▸ congrArg f hi⟩⟩

/-- (CSLib: `RelSeries.mem_or_mem_of_mem_smash`) -/
theorem RelSeries.mem_or_mem_of_last_eq_head_of_mem_smash {α : Type*} {r : SetRel α α} {p q : RelSeries r} {h : p.last = q.head} {a : α}
    (ha : a ∈ p.smash q h) : a ∈ p ∨ a ∈ q := by
  obtain ⟨j, rfl⟩ := ha
  exact Fin.addCases (m := p.length) (n := q.length + 1) (fun j => .inl ⟨j.castSucc, by simp [RelSeries.smash]⟩)
    (fun j => .inr ⟨j, by simp [RelSeries.smash]⟩) j

end Paclib
