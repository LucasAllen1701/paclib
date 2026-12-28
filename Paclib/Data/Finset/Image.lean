/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finset.Image`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset in
/-- (Tau Ceti: `Finset.map_swap_eq_self_iff`) -/
theorem Finset.toEmbedding_swap_map_eq_iff {α : Type*} [DecidableEq α] (a b : α) (s : Finset α) :
    s.map (Equiv.swap a b).toEmbedding = s ↔ (a ∈ s ↔ b ∈ s) := by
  have h_mem_map (x : α) : x ∈ s.map (Equiv.swap a b).toEmbedding ↔ Equiv.swap a b x ∈ s := by
    rw [mem_map_equiv, Equiv.symm_swap]
  have h_mp (h : s.map (Equiv.swap a b).toEmbedding = s) : a ∈ s ↔ b ∈ s := by
    simpa only [h, Equiv.swap_apply_left] using h_mem_map a
  have h_swap_mem_iff (h : a ∈ s ↔ b ∈ s) (x : α) : Equiv.swap a b x ∈ s ↔ x ∈ s := by
    grind [Equiv.swap_apply_def]
  show s.map (Equiv.swap a b).toEmbedding = s ↔ (a ∈ s ↔ b ∈ s)
  exact ⟨h_mp, fun h => ext fun x => (h_mem_map x).trans (h_swap_mem_iff h x)⟩

end Paclib
