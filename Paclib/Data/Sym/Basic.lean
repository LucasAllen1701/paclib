/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Sym.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Sym.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Sym in
/-- (Tau Ceti: `Sym.map_append`) -/
theorem Sym.map_append {X Y : Type*} {d e : ℕ} (f : X → Y) (s : Sym X d) (t : Sym X e) :
    Sym.map f (s.append t) = (Sym.map f s).append (Sym.map f t) :=
  Subtype.ext <| by simp [Multiset.map_add]

open _root_.Sym in
/-- (Tau Ceti: `Sym.mem_range_map`) -/
theorem Sym.mem_range_map_iff {α β : Type*} {n : ℕ} (f : α → β) {w : Sym β n} :
    w ∈ Set.range (Sym.map f) ↔ ∀ b ∈ w, b ∈ Set.range f := by
  have h_mem_range_map_of_mem_range (hw : ∀ b ∈ w, b ∈ Set.range f) : w ∈ Set.range (map f) := by
    choose g hg using fun b : {b // b ∈ w} => hw b b.2
    exact ⟨Sym.map g w.attach,
      (Sym.map_map _ _ _).trans ((Sym.map_congr fun b _ => hg b).trans w.attach_map_coe)⟩
  show w ∈ Set.range (Sym.map f) ↔ ∀ b ∈ w, b ∈ Set.range f
  refine ⟨?_, fun hw => ?_⟩
  · rintro ⟨s, rfl⟩ b hb
    obtain ⟨a, -, rfl⟩ := Sym.mem_map.1 hb
    exact Set.mem_range_self a
  · exact h_mem_range_map_of_mem_range hw

end Paclib
