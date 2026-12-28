/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.WellFoundedSet`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Set in
/-- (Tau Ceti: `Set.IsPWO.of_finite_inter_Iic`) -/
theorem Set.IsPWO.of_finite_inter_Iic {α : Type*} [LinearOrder α] {s : Set α} (hs : ∀ a ∈ s, (s ∩ Iic a).Finite) : s.IsPWO := by
  have h_lt_zero (f : ℕ → α) (h : ¬∃ n, 0 < n ∧ f 0 ≤ f n) : ∀ (n : ℕ), 0 < n → f n < f 0 := by
    simpa using h
  have h_mem_Iic_zero_of_lt_zero_of_pos (f : ℕ → α) (h : ∀ (n : ℕ), 0 < n → f n < f 0) (n : ℕ) (hn : 0 < n) : f n ∈ Iic (f 0) := (h n hn).le
  have hmem (f : ℕ → α) (hf : ∀ (n : ℕ), f n ∈ s) (h : ∀ (n : ℕ), 0 < n → f n < f 0) (n : ℕ) : f n ∈ s ∩ Iic (f 0) := by
    refine ⟨hf n, ?_⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · exact le_rfl
    · exact h_mem_Iic_zero_of_lt_zero_of_pos f h n hn
  show s.IsPWO
  rw [IsPWO, partiallyWellOrderedOn_iff_exists_lt]
  intro f hf
  by_cases h : ∃ n, 0 < n ∧ f 0 ≤ f n
  · obtain ⟨n, hn, h⟩ := h
    exact ⟨0, n, hn, h⟩
  obtain ⟨m, n, hmn, hfmn⟩ := (hs (f 0) (hf 0)).exists_lt_map_eq_of_forall_mem (hmem f hf (h_lt_zero f h))
  exact ⟨m, n, hmn, hfmn.le⟩

end Paclib
