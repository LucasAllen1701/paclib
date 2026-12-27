/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.LinearAlgebra.Dimension.Finrank`.
-/

namespace Paclib

open Module
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- (crypto-notes: `Submodule.finrank_map_of_injective`) -/
theorem Submodule.finrank_map_of_injective {f : V →ₗ[K] W} (hf : Function.Injective f) (S : Submodule K V) :
    finrank K (S.map f) = finrank K S := (S.equivMapOfInjective f hf).finrank_eq.symm

end Paclib
