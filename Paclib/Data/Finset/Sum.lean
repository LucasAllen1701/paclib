/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finset.Sum`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset in
/-- (Tau Ceti: `Finset.image_sumMap_disjSum`) -/
theorem Finset.image_map_disjSum {α β γ δ : Type*} [DecidableEq γ] [DecidableEq δ] (s : Finset α) (t : Finset β)
    (f : α → γ) (g : β → δ) :
    (s.disjSum t).image (Sum.map f g) = (s.image f).disjSum (t.image g) := by
  ext (x | x) <;> simp [mem_image, mem_disjSum, Sum.exists]

open _root_.Finset in
/-- (Tau Ceti: `Finset.toLeft_image_sumMap`) -/
theorem Finset.toLeft_image_map {α β γ δ : Type*} [DecidableEq γ] [DecidableEq δ] (s : Finset (α ⊕ β)) (f : α → γ) (g : β → δ) :
    (s.image (Sum.map f g)).toLeft = s.toLeft.image f := by
  conv_lhs => rw [← toLeft_disjSum_toRight (u := s), image_map_disjSum]
  simp

open _root_.Finset in
/-- (Tau Ceti: `Finset.toRight_image_sumMap`) -/
theorem Finset.toRight_image_map {α β γ δ : Type*} [DecidableEq γ] [DecidableEq δ] (s : Finset (α ⊕ β)) (f : α → γ) (g : β → δ) :
    (s.image (Sum.map f g)).toRight = s.toRight.image g := by
  conv_lhs => rw [← toLeft_disjSum_toRight (u := s), image_map_disjSum]
  simp

open _root_.Finset in
/-- (Tau Ceti: `Finset.toLeft_filter`) -/
theorem Finset.toLeft_filter {α β : Type*} (s : Finset (α ⊕ β)) (p : α ⊕ β → Prop) [DecidablePred p] :
    {x ∈ s | p x}.toLeft = {a ∈ s.toLeft | p (Sum.inl a)} := by
  ext
  simp

open _root_.Finset in
/-- (Tau Ceti: `Finset.toRight_filter`) -/
theorem Finset.toRight_filter {α β : Type*} (s : Finset (α ⊕ β)) (p : α ⊕ β → Prop) [DecidablePred p] :
    {x ∈ s | p x}.toRight = {b ∈ s.toRight | p (Sum.inr b)} := by
  ext
  simp

open _root_.Finset in
/-- (Tau Ceti: `Finset.disjoint_disjSum_iff`) -/
theorem Finset.disjoint_disjSum_iff {α β : Type*} {ρ : Finset (α ⊕ β)} {s : Finset α} {t : Finset β} :
    Disjoint ρ (s.disjSum t) ↔ Disjoint ρ.toLeft s ∧ Disjoint ρ.toRight t := by
  simp [disjoint_left, Sum.forall]

end Paclib
