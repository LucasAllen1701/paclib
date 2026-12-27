/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.SetTheory.Cardinal.Basic

/-!
# The least cardinality of a set with a property

The cofinality of an order is the least cardinality of a cofinal set, the density of a space is that of a dense set, and the rank of a
submodule is that of a generating set. The property is a variable here.

| Definition | Property of `s` |
|---|---|
| Mathlib's `Order.cof α` | `IsCofinal s` |
| Mathlib's `Submodule.spanRank p` | `Submodule.span R s = p` |
| formal-conjectures' `TopologicalSpace.density X`, up to `+ ℵ₀` | `Dense s` |
| formal-conjectures' `TopologicalSpace.networkWeight X`, up to `+ ℵ₀` | `IsNetwork s` |

`CaseStudies/LeastCard/Links.lean` links them. See [cofinality](https://en.wikipedia.org/wiki/Cofinality) and
[cardinal functions in topology](https://en.wikipedia.org/wiki/Cardinal_function).

## Main definitions

* `Paclib.leastCard p`: the least cardinality of a set `s` with `p s`. If there is none, it is `0`.

## Proved once

* `leastCard_le_mk`, `exists_mk_eq_leastCard`: it is a lower bound, and some set attains it.
* `leastCard_le_iff`, `le_leastCard_iff`, `leastCard_eq_zero_iff`, `leastCard_le_aleph0_iff`.
* `lift_leastCard_le_lift_leastCard`, `lift_leastCard_le_of_image`, `leastCard_le_leastCard`: to compare two of them.
-/

universe u v

namespace Paclib

open Cardinal

/-- The least cardinality of a set with the property `p`. If there is none, it is `0`. -/
noncomputable def leastCard {α : Type u} (p : Set α → Prop) : Cardinal.{u} := ⨅ s : {s : Set α // p s}, #s.1

variable {α : Type u} {β : Type v} {p : Set α → Prop} {q : Set β → Prop} {s : Set α} {c : Cardinal.{u}}

theorem leastCard_le_mk (hs : p s) : leastCard p ≤ #s := ciInf_le' (fun s : {s : Set α // p s} => #s.1) ⟨s, hs⟩

theorem exists_mk_eq_leastCard (h : ∃ s, p s) : ∃ s, p s ∧ #s = leastCard p := by
  have h_nonempty : Nonempty {s // p s} := h.elim fun s hs => ⟨⟨s, hs⟩⟩
  show ∃ s, p s ∧ #s = leastCard p
  obtain ⟨⟨s, hs⟩, h_eq⟩ := ciInf_mem fun s : {s : Set α // p s} => #s.1
  exact ⟨s, hs, h_eq⟩

theorem leastCard_le_iff (h : ∃ s, p s) : leastCard p ≤ c ↔ ∃ s, p s ∧ #s ≤ c :=
  ⟨fun hc => (exists_mk_eq_leastCard h).imp fun _ hs => ⟨hs.1, hs.2.trans_le hc⟩, fun ⟨_, hs, hc⟩ => (leastCard_le_mk hs).trans hc⟩

theorem le_leastCard_iff (h : ∃ s, p s) : c ≤ leastCard p ↔ ∀ s, p s → c ≤ #s := by
  refine ⟨fun hc s hs => hc.trans (leastCard_le_mk hs), fun hc => ?_⟩
  obtain ⟨s, hs, h_eq⟩ := exists_mk_eq_leastCard h
  exact h_eq ▸ hc s hs

theorem leastCard_eq_zero_iff (h : ∃ s, p s) : leastCard p = 0 ↔ p ∅ := by
  rw [← nonpos_iff_eq_zero, leastCard_le_iff h]
  exact ⟨fun ⟨_, hs, h_le⟩ => mk_set_eq_zero_iff.1 (nonpos_iff_eq_zero.1 h_le) ▸ hs, fun h_empty => ⟨∅, h_empty, by simp⟩⟩

theorem leastCard_le_aleph0_iff (h : ∃ s, p s) : leastCard p ≤ ℵ₀ ↔ ∃ s, p s ∧ s.Countable := by
  simp only [leastCard_le_iff h, le_aleph0_iff_set_countable]

/-- If each set with `p` gives one with `q` that is no larger, then the least cardinality for `q` is at most that for `p`. -/
theorem lift_leastCard_le_lift_leastCard (h : ∃ s, p s) (H : ∀ s, p s → ∃ t, q t ∧ lift.{u} #t ≤ lift.{v} #s) :
    lift.{u} (leastCard q) ≤ lift.{v} (leastCard p) := by
  obtain ⟨s, hs, h_eq⟩ := exists_mk_eq_leastCard h
  obtain ⟨t, ht, h_le⟩ := H s hs
  exact h_eq ▸ (lift_le.2 (leastCard_le_mk ht)).trans h_le

/-- If `f` maps sets with `p` to sets with `q`, then the least cardinality for `q` is at most that for `p`. -/
theorem lift_leastCard_le_of_image (h : ∃ s, p s) (f : α → β) (H : ∀ s, p s → q (f '' s)) :
    lift.{u} (leastCard q) ≤ lift.{v} (leastCard p) :=
  lift_leastCard_le_lift_leastCard h fun s hs => ⟨f '' s, H s hs, mk_image_le_lift⟩

/-- A weaker property has a smaller least cardinality. -/
theorem leastCard_le_leastCard {q : Set α → Prop} (h : ∃ s, p s) (H : ∀ s, p s → q s) : leastCard q ≤ leastCard p :=
  (le_leastCard_iff h).2 fun s hs => leastCard_le_mk (H s hs)

end Paclib
