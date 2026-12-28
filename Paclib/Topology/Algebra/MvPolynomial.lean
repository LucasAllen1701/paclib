/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Topology.Algebra.MvPolynomial`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.MvPolynomial _root_.Metric _root_.Set in
/-- The complement of a hypersurface is open. (abc-lean: `MvPolynomial.isOpen_eval_ne_zero`) -/
theorem MvPolynomial.isOpen_eval_ne_zero {𝕜 σ : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [IsTopologicalSemiring 𝕜] [T2Space 𝕜] (h : MvPolynomial σ 𝕜) :
    IsOpen {ξ | eval ξ h ≠ 0} :=
  isOpen_ne_fun (continuous_eval h) continuous_const

end Paclib
