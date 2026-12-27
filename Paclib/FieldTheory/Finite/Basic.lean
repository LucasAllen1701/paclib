/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.FieldTheory.Finite.Basic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.FieldTheory.Finite.Basic`.
-/

namespace Paclib

open _root_.FiniteField Finset _root_.Polynomial

/-- (crypto-notes: `FiniteField.frobeniusAlgHom_pow_apply`) -/
theorem FiniteField.frobeniusAlgHom_pow_apply (K : Type*) [Field K] [Fintype K] (R : Type*) [CommRing R] [Algebra K R]
    (n : ℕ) (x : R) : (frobeniusAlgHom K R ^ n) x = x ^ Fintype.card K ^ n := by
  rw [AlgHom.coe_pow, coe_frobeniusAlgHom, pow_iterate]

/-- (crypto-notes: `FiniteField.sum_pow_card_pow`) -/
theorem FiniteField.sum_pow_card_pow (K : Type*) [Field K] [Fintype K] {R : Type*} [CommRing R] [Algebra K R] {ι : Type*}
    (s : Finset ι) (x : ι → R) (n : ℕ) : (∑ i ∈ s, x i) ^ Fintype.card K ^ n = ∑ i ∈ s, x i ^ Fintype.card K ^ n := by
  simp only [← FiniteField.frobeniusAlgHom_pow_apply, map_sum]

/-- In an extension field, the Frobenius map fixes exactly the base field. (crypto-notes:
`FiniteField.pow_card_eq_self_iff`) -/
theorem FiniteField.pow_card_eq_iff {K : Type*} [Field K] [Fintype K] {L : Type*} [Field L] [Algebra K L] {x : L} :
    x ^ Fintype.card K = x ↔ ∃ a : K, algebraMap K L a = x := by
  have h_splits_X : (X ^ Fintype.card K - X : K[X]).Splits := splits_iff_card_roots.2 <| by
    rw [roots_X_pow_card_sub_X, natDegree_X_pow_sub_X Fintype.one_lt_card]; rfl
  show x ^ Fintype.card K = x ↔ ∃ a : K, algebraMap K L a = x
  exact ⟨fun h => h_splits_X.mem_range_of_isRoot (X_pow_sub_X_ne_zero Fintype.one_lt_card) (by simp [h]),
    fun ⟨a, ha⟩ => by rw [← ha, ← map_pow, pow_card]⟩

end Paclib
