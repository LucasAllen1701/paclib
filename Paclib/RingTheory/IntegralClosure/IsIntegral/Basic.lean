/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.IsIntegral _root_.Algebra _root_.PrimeSpectrum _root_.Set in
/-- An element that is integral over the preimage of a subalgebra `E` has an image that is
integral over `E`. (abc-lean: `IsIntegral.map_of_comap`) -/
theorem IsIntegral.map_of_comap {R C Ω : Type*} [CommRing R] [CommRing C] [CommRing Ω]
    [Algebra R C] [Algebra R Ω] {φ : C →ₐ[R] Ω} {E : Subalgebra R Ω} {x : C}
    (hx : IsIntegral (E.comap φ) x) :
    IsIntegral E (φ x) :=
  hx.map_of_comp_eq (φ.toRingHom.restrict (E.comap φ) E fun _ => id) φ.toRingHom rfl

end Paclib
