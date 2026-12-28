/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Filter.ZeroAndBoundedAtFilter`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset _root_.Filter in
/-- (Tau Ceti: `Filter.ZeroAtFilter.sum`) -/
theorem Filter.ZeroAtFilter.sum {α β ι : Type*} {l : Filter α} {s : Finset ι} {f : ι → α → β} [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β]
    (h : ∀ i ∈ s, ZeroAtFilter l (f i)) : ZeroAtFilter l (∑ i ∈ s, f i) :=
  sum_mem (S := zeroAtFilterAddSubmonoid l) h

open _root_.Finset _root_.Filter in
/-- (Tau Ceti: `Filter.BoundedAtFilter.sum`) -/
theorem Filter.BoundedAtFilter.sum {α β ι : Type*} {l : Filter α} {s : Finset ι} {f : ι → α → β} [SeminormedAddCommGroup β]
    (h : ∀ i ∈ s, BoundedAtFilter l (f i)) : BoundedAtFilter l (∑ i ∈ s, f i) :=
  Finset.sum_induction f (BoundedAtFilter l) (fun _ _ => BoundedAtFilter.add)
    (const_boundedAtFilter l 0) h

end Paclib
