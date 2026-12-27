/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.
-/
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.GroupWithZero.Nat`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `dvd_sub_iff_right'`) -/
theorem Nat.dvd_sub_iff_right_or_le {a b c : ℕ} (h : a ∣ b) : a ∣ b - c ↔ a ∣ c ∨ b ≤ c := by
  rcases le_total b c with hbc | hcb
  · simp [hbc]
  · rw [Nat.dvd_sub_iff_right hcb h]
    exact ⟨.inl, fun h' => h'.elim id fun h' => hcb.antisymm h' ▸ h⟩

/-- (formal-conjectures: `dvd_sub_iff_left'`) -/
theorem Nat.dvd_sub_iff_left_or_le {a b c : ℕ} (h : a ∣ c) : a ∣ b - c ↔ a ∣ b ∨ b ≤ c := by
  rcases le_total b c with hbc | hcb
  · simp [hbc]
  · rw [Nat.dvd_sub_iff_left hcb h]
    exact ⟨.inl, fun h' => h'.elim id fun h' => h'.antisymm hcb ▸ h⟩

end Paclib
