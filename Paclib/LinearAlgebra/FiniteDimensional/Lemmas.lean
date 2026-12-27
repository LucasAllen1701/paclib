/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas`.
-/

namespace Paclib

open Module
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Rank and nullity, for a linear map restricted to a subspace. (crypto-notes:
`Submodule.finrank_map_add_finrank_inf_ker`) -/
theorem Submodule.finrank_map_add_finrank_inf_ker (f : V →ₗ[K] W) (S : Submodule K V) [FiniteDimensional K S] :
    finrank K (S.map f) + finrank K (S ⊓ LinearMap.ker f : Submodule K V) = finrank K S := by
  rw [← (f.domRestrict S).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, ← S.map_comap_subtype,
    Submodule.finrank_map_subtype_eq]
  rfl

/-- Codimension is subadditive. (crypto-notes: `Submodule.finrank_add_finrank_le_finrank_inf_add`) -/
theorem Submodule.finrank_add_finrank_le_finrank_inf_add [FiniteDimensional K V] (S T : Submodule K V) :
    finrank K S + finrank K T ≤ finrank K (S ⊓ T : Submodule K V) + finrank K V := by
  have := S.finrank_sup_add_finrank_inf_eq T
  have h_finrank_subtype_mem_sup_le := (S ⊔ T).finrank_le
  show finrank K S + finrank K T ≤ finrank K (S ⊓ T : Submodule K V) + finrank K V
  omega

end Paclib
