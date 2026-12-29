/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0. The proof of
`Submodule.finrank_map_add_finrank_inf_ker` is adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas`.
-/

namespace Paclib

open Module
variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Rank and nullity, for a linear map restricted to a subspace. (crypto-notes and abc-lean:
`Submodule.finrank_map_add_finrank_inf_ker`. The proof is abc-lean's, which holds over any division ring.) -/
theorem Submodule.finrank_map_add_finrank_inf_ker {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (S : Submodule K V) [FiniteDimensional K S] :
    finrank K (S.map f) + finrank K (S ⊓ LinearMap.ker f : Submodule K V) = finrank K S := by
  simpa [← finrank_eq_rank, ← Nat.cast_add] using f.lift_rank_map_add_rank_inf_ker S

/-- Codimension is subadditive. (crypto-notes: `Submodule.finrank_add_finrank_le_finrank_inf_add`) -/
theorem Submodule.finrank_add_finrank_le_finrank_inf_add [FiniteDimensional K V] (S T : Submodule K V) :
    finrank K S + finrank K T ≤ finrank K (S ⊓ T : Submodule K V) + finrank K V := by
  have := S.finrank_sup_add_finrank_inf_eq T
  have h_finrank_subtype_mem_sup_le := (S ⊔ T).finrank_le
  show finrank K S + finrank K T ≤ finrank K (S ⊓ T : Submodule K V) + finrank K V
  omega

end Paclib
