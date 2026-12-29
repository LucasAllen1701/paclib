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
variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- (crypto-notes: `Submodule.finrank_map_of_injective`, there for vector spaces) -/
theorem Submodule.finrank_map_of_injective {f : M →ₗ[R] N} (hf : Function.Injective f) (S : Submodule R M) :
    finrank R (S.map f) = finrank R S := (S.equivMapOfInjective f hf).finrank_eq.symm

end Paclib
