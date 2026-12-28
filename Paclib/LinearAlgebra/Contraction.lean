/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.LinearAlgebra.Contraction
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.LinearAlgebra.Contraction`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.LinearMap _root_.Module in
/-- The natural map `Dual k V ⊗ W → Hom(V, W)` is injective, also in infinite dimension. (Its
image consists of the maps of finite rank.) (abc-lean: `dualTensorHom_injective`) -/
theorem dualTensorHom_injective {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] :
    Function.Injective (dualTensorHom k V W) := by
  classical
  let b := Basis.ofVectorSpace k W
  let coeff := TensorProduct.equivFinsuppOfBasisRight (M := Dual k V) b
  have coeff_eq (x i) : coeff x i = b.coord i ∘ₗ dualTensorHom k V W x := by
    induction x <;> simp [*, coeff, comp_add, LinearMap.ext_iff, mul_comm]
  show Function.Injective (dualTensorHom k V W)
  exact fun x y eq => coeff.injective (Finsupp.ext fun i => by rw [coeff_eq, coeff_eq, eq])

end Paclib
