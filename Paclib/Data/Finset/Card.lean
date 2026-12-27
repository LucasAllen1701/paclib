/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2026 Samuel Schlesinger.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finset.Card`

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset in
/-- If an involution of `s` maps a point without `p` to one with `p`, then at most half of the points are without `p`.
(CSLib: `card_filter_not_le_card_filter_of_involution`) -/
theorem Finset.card_filter_not_le_card_filter {α : Type*} {s : Finset α} {f : α → α} {p : α → Prop} [DecidablePred p]
    (hf : ∀ x ∈ s, f (f x) = x) (hfs : ∀ x ∈ s, f x ∈ s) (hp : ∀ x ∈ s, p x ∨ p (f x)) :
    #{x ∈ s | ¬p x} ≤ #{x ∈ s | p x} := by
  have h_mapsTo : Set.MapsTo f {x ∈ s | ¬p x} {x ∈ s | p x} := by grind [Set.MapsTo]
  have h_injOn : Set.InjOn f {x ∈ s | ¬p x} := by grind [Set.InjOn]
  show #{x ∈ s | ¬p x} ≤ #{x ∈ s | p x}
  exact card_le_card_of_injOn f (by simpa using h_mapsTo) (by simpa using h_injOn)

open _root_.Finset in
/-- (CSLib: `card_div_two_le_card_filter_of_involution`) -/
theorem Finset.card_le_two_mul_card_filter {α : Type*} {s : Finset α} {f : α → α} {p : α → Prop} [DecidablePred p]
    (hf : ∀ x ∈ s, f (f x) = x) (hfs : ∀ x ∈ s, f x ∈ s) (hp : ∀ x ∈ s, p x ∨ p (f x)) : #s ≤ 2 * #{x ∈ s | p x} := by
  have h_card_filter_not_le := Finset.card_filter_not_le_card_filter hf hfs hp
  have h_card_filter_add : #{x ∈ s | p x} + #{x ∈ s | ¬p x} = #s := card_filter_add_card_filter_not p
  show #s ≤ 2 * #{x ∈ s | p x}
  omega

end Paclib
