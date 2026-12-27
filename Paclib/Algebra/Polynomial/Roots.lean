/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Algebra.Polynomial.Roots

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Algebra.Polynomial.Roots`.
-/

namespace Paclib

open _root_.Polynomial Finset
variable {R : Type*}
variable [CommRing R] [IsDomain R] {p : R[X]}

/-- (crypto-notes: `Polynomial.card_le_natDegree_of_eval_eq_zero`) -/
theorem Polynomial.card_le_natDegree (hp : p ≠ 0) {Z : Finset R} (h : ∀ a ∈ Z, p.eval a = 0) : #Z ≤ p.natDegree :=
  card_le_degree_of_subset_roots fun a ha => (mem_roots hp).2 (h a ha)

/-- (crypto-notes: `Polynomial.sum_rootMultiplicity_le_natDegree`) -/
theorem Polynomial.sum_rootMultiplicity_le_natDegree (p : R[X]) (s : Finset R) : ∑ a ∈ s, rootMultiplicity a p ≤ p.natDegree := by
  classical
  simp only [← count_roots]
  exact (sum_le_sum_of_subset (subset_union_left (s₂ := p.roots.toFinset))).trans
    ((Multiset.sum_count_eq_card fun a ha => mem_union_right _ (Multiset.mem_toFinset.2 ha)).trans_le (card_roots' p))

/-- A polynomial that vanishes on a set is a multiple of the product of `X - a` over that set. (crypto-notes:
`Polynomial.prod_X_sub_C_dvd_of_eval_eq_zero`) -/
theorem Polynomial.prod_X_sub_C_dvd {s : Finset R} (h : ∀ a ∈ s, p.eval a = 0) : ∏ a ∈ s, (X - C a) ∣ p := by
  have h_prod_X_sub_C_dvd (hp : p = 0) : ∏ a ∈ s, (X - C a) ∣ p := by
    simp [hp]
  show ∏ a ∈ s, (X - C a) ∣ p
  by_cases hp : p = 0
  · exact h_prod_X_sub_C_dvd hp
  · exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hp s.val).2
      ((Multiset.le_iff_subset s.nodup).2 fun a ha => (mem_roots hp).2 (h a ha))

end Paclib
