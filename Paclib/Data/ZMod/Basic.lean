/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.ZMod.Basic`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Matrix in
/-- Two integer matrices have the same reduction modulo `N` if and only if they differ by `N`
times an integer matrix. (abc-lean: `Matrix.map_zmod_eq_iff`) -/
theorem Matrix.map_intCast_eq_map_intCast_iff {ι κ : Type*} {Y Z : Matrix ι κ ℤ} {N : ℕ} :
    Y.map ((↑) : ℤ → ZMod N) = Z.map (↑) ↔ ∃ A, Z - Y = N • A := by
  simp only [← ext_iff, map_apply, ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_def, Classical.skolem]
  rfl

open _root_.Matrix in
/-- An integer matrix reduces to the identity modulo `N` if and only if it has the form `1 + N A`.
(abc-lean: `Matrix.map_zmod_eq_one_iff`) -/
theorem Matrix.map_intCast_eq_one_iff {l : Type*} [DecidableEq l] {T : Matrix l l ℤ}
    {N : ℕ} :
    T.map ((↑) : ℤ → ZMod N) = 1 ↔ ∃ A, T = 1 + N • A := by
  simp only [← sub_eq_iff_eq_add', ← map_intCast_eq_map_intCast_iff]
  simp [eq_comm]

open _root_.Matrix in
/-- The image of a square integer matrix `B` with nonzero determinant has the index `|det B|` in
the group of integer vectors. (abc-lean: `Matrix.natCard_quotient_range_mulVecLin`) -/
theorem Matrix.natCard_quotient_range_mulVecLin {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℤ} (det_ne : B.det ≠ 0) :
    Nat.card ((m → ℤ) ⧸ B.mulVecLin.range) = B.det.natAbs := by
  rw [← LinearMap.det_toLin' B]
  exact (B.mulVecLin.range.natAbs_det_equiv
    (LinearEquiv.ofInjective _ (mulVec_injective_of_det_ne_zero det_ne))).symm

end Paclib
