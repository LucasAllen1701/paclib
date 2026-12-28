/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Matrix _root_.Polynomial _root_.Module in
/-- A matrix over a perfect field is semisimple if and only if its minimal polynomial is
separable. (abc-lean: `Matrix.isSemisimple_mulVecLin_iff`) -/
theorem Matrix.isSemisimple_mulVecLin_iff {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {A : Matrix ι ι K} [PerfectField K] :
    End.IsSemisimple A.mulVecLin ↔ (minpoly K A).Separable := by
  rw [PerfectField.separable_iff_squarefree, ← minpoly_toLin' A]
  exact ⟨fun h => h.minpoly_squarefree,
    fun h => End.isSemisimple_of_squarefree_aeval_eq_zero h (minpoly.aeval K _)⟩

end Paclib
