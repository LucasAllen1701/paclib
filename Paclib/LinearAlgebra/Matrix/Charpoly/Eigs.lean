/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Matrix _root_.Polynomial in
/-- The spectrum of a matrix over a field is its set of eigenvalues. (abc-lean:
`Matrix.mem_spectrum_iff_exists_mulVec_eq`) -/
theorem Matrix.mem_spectrum_iff_exists_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type*} [Field K] {A : Matrix ι ι K} {a : K} :
    a ∈ spectrum K A ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = a • v := by
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff,
    Submodule.ne_bot_iff]
  simp [and_comm]

end Paclib
