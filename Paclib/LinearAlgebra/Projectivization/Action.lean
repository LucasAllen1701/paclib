/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.LinearAlgebra.Projectivization.Action`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Projectivization _root_.Matrix _root_.MulAction in
open scoped _root_.LinearAlgebra.Projectivization in
/-- A linear action moves the line `x` to the line `y` if and only if it moves the vector that
spans `x` into `y`. (abc-lean: `Projectivization.smul_eq_iff_exists_smul_rep`) -/
theorem Projectivization.smul_eq_iff {Γ K V : Type*} [Group Γ] [DivisionRing K]
    [AddCommGroup V] [Module K V] [DistribMulAction Γ V] [SMulCommClass Γ K V] {g : Γ}
    {x y : ℙ K V} :
    g • x = y ↔ ∃ t : K, t • y.rep = g • x.rep := by
  conv_lhs => rw [← x.mk_rep, ← y.mk_rep, smul_mk, mk_eq_mk_iff']

end Paclib
