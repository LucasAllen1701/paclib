/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.LinearAlgebra.Finsupp.Supported`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finsupp in
/-- The range of `Finsupp.mapDomain f` is the functions that vanish off the range of `f`, for any `f`.
(Tau Ceti: `Finsupp.mem_range_mapDomain_iff'`) -/
theorem Finsupp.mem_range_mapDomain_iff' {α β M : Type*} [AddCommMonoid M] (f : α → β) (x : β →₀ M) :
    x ∈ Set.range (mapDomain f) ↔ ∀ b ∉ Set.range f, x b = 0 := by
  have h_range_lmapDomain : LinearMap.range (lmapDomain M ℕ f) = supported M ℕ (Set.range f) := by
    simpa only [supported_univ, Submodule.map_top, Set.image_univ] using
      lmapDomain_supported M ℕ f Set.univ
  show x ∈ Set.range (mapDomain f) ↔ ∀ b ∉ Set.range f, x b = 0
  simpa only [LinearMap.mem_range, lmapDomain_apply, mem_supported', Set.mem_range] using
    SetLike.ext_iff.1 h_range_lmapDomain x

end Paclib
