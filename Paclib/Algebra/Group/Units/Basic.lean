/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Group.Units.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (Tau Ceti: a step of `ZMod.BinaryQuadraticForm.exists_ternary_complement_sq_add_mul_add_sq_of_modEq_four`, there in
`ZMod (2 ^ (k + 1))`) -/
theorem Units.mul_inv_cancel_comm_assoc {M : Type*} [CommMonoid M] (u : Mˣ) (a : M) : (u : M) * (a * ↑u⁻¹) = a := by
  rw [mul_left_comm, Units.mul_inv, mul_one]

end Paclib
