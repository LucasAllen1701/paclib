/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Topology.Compactness.Compact`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.IsCompact _root_.Filter _root_.Topology _root_.Set in
/-- Let `K` be compact. Suppose that for each `y ∈ K` the property `P a z` holds for all `z` near
`y` and all `a` far enough along the filter `l`. Then `P a` holds on all of `K` for all `a` far
enough along `l`. (abc-lean: `IsCompact.eventually_forall_mem`) -/
theorem IsCompact.eventually_forall {X : Type*} [TopologicalSpace X] {K : Set X} {α : Type*}
    (hK : IsCompact K) {l : Filter α} {P : α → X → Prop}
    (locally : ∀ y ∈ K, ∀ᶠ p in l ×ˢ 𝓝 y, P p.1 p.2) :
    ∀ᶠ a in l, ∀ y ∈ K, P a y :=
  (hK.mem_prod_nhdsSet_of_forall locally |> Eventually.curry).mono fun _ =>
    Eventually.self_of_nhdsSet

end Paclib
