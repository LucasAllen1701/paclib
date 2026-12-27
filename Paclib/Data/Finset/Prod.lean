/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Ring.Nat
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finset.Prod`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset in
/-- (formal-conjectures: `two_mul_card_product_filter_lt`) -/
theorem Finset.two_mul_card_filter_fst_lt_snd_prod {α : Type*} [LinearOrder α] (s : Finset α) :
    2 * #{p ∈ s ×ˢ s | p.1 < p.2} = #s * (#s - 1) := by
  have h_card_gt : #{p ∈ s ×ˢ s | p.2 < p.1} = #{p ∈ s ×ˢ s | p.1 < p.2} := card_equiv (.prodComm ..) (by simp [and_comm])
  have h_offDiag_eq : s.offDiag = {p ∈ s ×ˢ s | p.1 < p.2} ∪ {p ∈ s ×ˢ s | p.2 < p.1} := by
    ext ⟨a, b⟩
    simp only [mem_offDiag, mem_union, mem_filter, mem_product, ne_iff_lt_or_gt]
    tauto
  have h_disjoint : Disjoint {p ∈ s ×ˢ s | p.1 < p.2} {p ∈ s ×ˢ s | p.2 < p.1} := disjoint_filter.2 fun _ _ h h' => h.asymm h'
  show 2 * #{p ∈ s ×ˢ s | p.1 < p.2} = #s * (#s - 1)
  rw [Nat.mul_sub_one, ← offDiag_card, h_offDiag_eq, card_union_of_disjoint h_disjoint, h_card_gt, two_mul]

end Paclib
