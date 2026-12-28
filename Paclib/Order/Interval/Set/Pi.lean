/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.Interval.Set.Pi
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Interval.Set.Pi`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Function _root_.Set in
/-- (Tau Ceti: `Set.mem_Icc_update_right`) -/
theorem Set.mem_Icc_update_right {ι : Type*} {π : ι → Type*} [DecidableEq ι] [∀ i, Preorder (π i)] {a b x : ∀ i, π i} {i : ι} {s : π i} (hx : x ∈ Icc a b) (hxs : x i ≤ s) : x ∈ Icc a (update b i s) :=
  ⟨hx.1, le_update_iff.2 ⟨hxs, fun j _ => hx.2 j⟩⟩

open _root_.Function _root_.Set in
/-- (Tau Ceti: `Set.mem_Icc_update_left`) -/
theorem Set.mem_Icc_update_left {ι : Type*} {π : ι → Type*} [DecidableEq ι] [∀ i, Preorder (π i)] {a b x : ∀ i, π i} {i : ι} {s : π i} (hx : x ∈ Icc a b) (hsx : s ≤ x i) : x ∈ Icc (update a i s) b :=
  ⟨update_le_iff.2 ⟨hsx, fun j _ => hx.1 j⟩, hx.2⟩

end Paclib
