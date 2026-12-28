/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.LinearAlgebra.Matrix.Trace`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Matrix in
/-- Matrices intertwined by an invertible matrix have the same trace. (abc-lean:
`SemiconjBy.trace_eq`) -/
theorem Matrix.SemiconjBy.trace_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
    [CommRing R] {g A B : Matrix ι ι R} (eq : SemiconjBy g A B) (unit : IsUnit g) :
    B.trace = A.trace := by
  rw [← trace_conj unit A, eq, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 unit)]

open _root_.Matrix in
/-- Over a field `K`, the trace of an idempotent matrix is its rank, cast to `K`. (abc-lean:
`IsIdempotentElem.trace_eq_rank`) -/
theorem Matrix.IsIdempotentElem.trace_eq_rank {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*}
    [Field K] {A : Matrix ι ι K} (idem : IsIdempotentElem A) :
    A.trace = A.rank := by
  rw [← trace_toLin'_eq]
  exact (LinearMap.IsIdempotentElem.isProj_range _ (idem.map toLinAlgEquiv')).trace

end Paclib
