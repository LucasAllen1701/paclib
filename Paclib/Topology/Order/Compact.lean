/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Topology.Order.Compact`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.IsCompact in
/-- In a preorder whose sets `Set.Iic a` are closed, each element of a compact set `s` lies above
a **minimal element** of `s`. (abc-lean: `IsCompact.exists_le_minimal`) -/
theorem IsCompact.exists_le_minimal {α : Type*} [TopologicalSpace α] [Preorder α]
    [ClosedIicTopology α] {s : Set α} (hs : IsCompact s) {x : α} (hx : x ∈ s) :
    ∃ m ≤ x, Minimal (· ∈ s) m := by
  have h_nonempty_of_mem (c : Set α) (y : α) (hy : y ∈ c) : Nonempty c := ⟨⟨y, hy⟩⟩
  have directed (c : Set α) (chain : IsChain (fun x1 x2 => x2 ≤ x1) c) : Directed (· ≥ ·) fun x : c => x.1 :=
    chain.directedOn.directed_val
  have h_exists_mem (c : Set α) (subset : c ⊆ s) (chain : IsChain (fun x1 x2 => x2 ≤ x1) c) (h_nonempty_of_mem : Nonempty c) :
      ∃ ub ∈ s, ∀ z ∈ c, ub ≤ z := by
    obtain ⟨b, hb, le⟩ := hs.inter_iInter_nonempty (fun x : c => Set.Iic x.1) (fun _ => isClosed_Iic) fun u =>
      ((directed c chain).finset_le u).elim fun b le => ⟨b.1, subset b.2, Set.mem_iInter₂.2 le⟩
    exact ⟨b, hb, fun x hx => Set.mem_iInter.1 le ⟨x, hx⟩⟩
  show ∃ m ≤ x, Minimal (· ∈ s) m
  refine zorn_ge_nonempty₀ s (fun c subset chain y hy => ?_) x hx
  exact h_exists_mem c subset chain (h_nonempty_of_mem c y hy)

end Paclib
