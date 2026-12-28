/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Set.PowersetCard
import Paclib.Data.Multiset.Fintype
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Set.PowersetCard`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Set.powersetCard in
/-- (Tau Ceti: `Set.powersetCard.map_injective`) -/
theorem Set.powersetCard.map_injective {α β : Type*} (n : ℕ) (f : α ↪ β) :
    Function.Injective (map n f) := by
  intro s t h
  show s = t
  apply Subtype.ext
  simpa only [val_map, Finset.map_inj] using congrArg Subtype.val h

open _root_.Set.powersetCard in
/-- (Tau Ceti: `Set.powersetCard.map_map`) -/
theorem Set.powersetCard.map_map {α β γ : Type*} (n : ℕ) (f : α ↪ β) (g : β ↪ γ) (s : _root_.Set.powersetCard α n) :
    map n g (map n f s) = map n (f.trans g) s :=
  Subtype.ext <| by simp only [val_map, Finset.map_map]

/-- Two injective listings give the same set if and only if they differ by a permutation.
(Tau Ceti: `Set.powersetCard.ofFinEmb_eq_iff_exists_perm`) -/
theorem Set.powersetCard.ofFinEmb_eq_ofFinEmb_iff {β : Type*} {r : ℕ} (f g : Fin r ↪ β) :
    _root_.Set.powersetCard.ofFinEmb r β f = _root_.Set.powersetCard.ofFinEmb r β g ↔ ∃ σ : Equiv.Perm (Fin r), g ∘ σ = f := by
  rw [← Multiset.map_val_univ_eq_map_val_univ_iff, ← Subtype.val_inj, ← Finset.val_inj]
  rfl

end Paclib
