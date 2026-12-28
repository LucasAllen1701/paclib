/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.LinearAlgebra.Basis.VectorSpace`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Module _root_.Module.Basis _root_.Function in
/-- An independent subset `s` of a spanning set `t` extends to a basis in `t`, which may be
indexed like a given basis. (abc-lean: `Module.Basis.exists_subset_range_subset`) -/
theorem Module.Basis.exists_subset_range_subset {K V ι : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (e : Basis ι K V) {s t : Set V} (hs : LinearIndepOn K id s) (subset : s ⊆ t)
    (spans : ⊤ ≤ Submodule.span K t) :
    ∃ b : Basis ι K V, s ⊆ .range b ∧ .range b ⊆ t := by
  let b := extendLe hs subset spans
  show ∃ b : Basis ι K V, s ⊆ .range b ∧ .range b ⊆ t
  use b.reindex (b.indexEquiv e)
  rw [range_reindex]
  exact ⟨subset_extendLe .., extendLe_subset ..⟩

open _root_.Module in
/-- A spanning set contains a basis, which may be indexed like a given basis. (abc-lean:
`Module.Basis.exists_forall_mem_of_span_eq_top`) -/
theorem Module.Basis.exists_forall_mem_of_span_eq_top {K V ι : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (e : Basis ι K V) {s : Set V} (spans : Submodule.span K s = ⊤) :
    ∃ b : Basis ι K V, ∀ i, b i ∈ s := by
  simpa [Set.range_subset_iff] using
    Paclib.Module.Basis.exists_subset_range_subset e (linearIndepOn_empty ..) s.empty_subset spans.ge

end Paclib
