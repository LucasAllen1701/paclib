/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Cocardinal
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Filter.CountableInter`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Function _root_.Function.Injective _root_.Filter _root_.Metric _root_.Set _root_.Topology in
/-- Under an injective map the preimage of a set with countable complement has countable
complement. (abc-lean: `Function.Injective.tendsto_cocountable`) -/
theorem Function.Injective.tendsto_cocountable {α β : Type*} {f : α → β} (hf : f.Injective) :
    Tendsto f cocountable cocountable :=
  fun _ hs => mem_cocountable.2 ((mem_cocountable.1 hs).preimage hf)

open _root_.Filter _root_.Set in
/-- A set meets every set with countable complement if and only if it is uncountable. (abc-lean:
`Filter.frequently_mem_cocountable`) -/
theorem Filter.frequently_mem_cocountable {α : Type*} {S : Set α} :
    (∃ᶠ z in cocountable, z ∈ S) ↔ ¬S.Countable :=
  mem_cocountable.not.trans (by simp [compl_def])

end Paclib
