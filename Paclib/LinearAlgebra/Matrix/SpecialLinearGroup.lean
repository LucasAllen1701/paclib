/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Matrix in
/-- The centre of `SL₂` is `{1, -1}`. (Tau Ceti: `Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one`) -/
theorem Matrix.SpecialLinearGroup.mem_center_fin_two_iff {R : Type*} [CommRing R] [NoZeroDivisors R] {γ : Matrix.SpecialLinearGroup (Fin 2) R} :
    γ ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) R) ↔ γ = 1 ∨ γ = -1 := by
  have h_eq_one_or {r : R} (hr : r ^ 2 = 1) (h : Matrix.scalar (Fin 2) r = γ) : γ = 1 ∨ γ = -1 :=
    (sq_eq_one_iff.1 hr).imp (fun h_one => Subtype.ext (by simpa [h_one] using h.symm))
      fun h_neg_one => Subtype.ext (by simpa [h_neg_one, map_neg] using h.symm)
  have h_of_mem_center (h : γ ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) R)) : γ = 1 ∨ γ = -1 := by
    obtain ⟨r, hr, h_scalar⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h
    exact h_eq_one_or hr h_scalar
  have h_neg_one_mem : (-1 : Matrix.SpecialLinearGroup (Fin 2) R) ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) R) :=
    Subgroup.mem_center_iff.2 fun g => by rw [neg_one_mul, mul_neg_one]
  have h_mem_center (h : γ = 1 ∨ γ = -1) : γ ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) R) :=
    h.elim (fun h => h ▸ Subgroup.one_mem _) (fun h => h ▸ h_neg_one_mem)
  show γ ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) R) ↔ γ = 1 ∨ γ = -1
  exact ⟨h_of_mem_center, h_mem_center⟩

end Paclib
