/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.SetTheory.Cardinal.Aleph`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

universe u w

namespace Paclib

open _root_.Cardinal _root_.Ordinal _root_.Set in
/-- (Tau Ceti: `mk_le_aleph_one_mul_of_mk_preimage_le`) -/
theorem Cardinal.mk_le_aleph_one_mul_of_mk_preimage_le {X : Type u} {r : X → Ordinal.{w}} {c : Cardinal.{u}} (hr : ∀ x, r x < ω₁)
    (hc : ∀ o < ω₁, #(r ⁻¹' {o}) ≤ c) : #X ≤ ℵ₁ * c := by
  let f : X → Iio (ω₁ : Ordinal.{w}) := fun x => ⟨r x, hr x⟩
  have hpre (o : ↑(Iio (ω_ 1))) : f ⁻¹' {o} = r ⁻¹' {o.1} := by
    ext x
    simp [f, Subtype.ext_iff]
  have hf : ∀ o, lift.{w + 1} #(f ⁻¹' {o}) ≤ lift.{w + 1} c := fun o => by
    rw [hpre o, Cardinal.lift_le]
    exact hc o.1 o.2
  have h_lift_mk_le := lift_mk_le_lift_mk_mul_of_lift_mk_preimage_le f hf
  show #X ≤ ℵ₁ * c
  rw [← Cardinal.lift_le.{w + 1}]
  simpa using h_lift_mk_le

end Paclib
