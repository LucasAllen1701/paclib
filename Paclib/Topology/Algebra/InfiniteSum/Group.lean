/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.
-/
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Topology.Algebra.InfiniteSum.Group`.

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (crypto-notes: `Summable.ite`) -/
theorem Summable.ite_zero {ι : Type*} {f : ι → ℝ} (hf : Summable f) (p : ι → Prop) [DecidablePred p] :
    Summable fun i => if p i then f i else 0 := by
  convert hf.indicator {i | p i} using 2 with i
  simp [Set.indicator]

open _root_.Filter Topology in
/-- (formal-conjectures: `Multipliable.tendsto_tprod_one`) -/
@[to_additive Paclib.Summable.tendsto_tsum_zero /-- (formal-conjectures: `Summable.tendsto_tsum_zero`) -/]
theorem Multipliable.tendsto_tprod_one {ι α β : Type*} [CommGroup α] [TopologicalSpace α] [IsTopologicalGroup α] {f : β → α}
    {l : Filter ι} {s : ι → Set β} (hf : Multipliable f) (hs : ∀ b, ∀ᶠ i in l, b ∉ s i) :
    Tendsto (fun i => ∏' b : s i, f b) l (𝓝 1) :=
  tendsto_iff_eventually.2 fun _ hp => (hf.tprod_vanishing hp).elim fun t ht =>
    (t.eventually_all.2 fun b _ => hs b).mono fun _ hi => ht _ (Set.disjoint_right.2 hi)

end Paclib
