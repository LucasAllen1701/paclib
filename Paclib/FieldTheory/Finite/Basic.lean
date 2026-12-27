/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.FieldTheory.Finite.Basic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.FieldTheory.Finite.Basic`.

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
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

/-- A case of Pocklington's primality test. (formal-conjectures: `prime_of_pocklington`) -/
theorem Nat.prime_of_isUnit_sub_one {n r : ℕ} {a : ZMod n} (hn : 1 < n) (hr : r.Prime) (h : n < r ^ 2) (ha : a ^ r = 1)
    (ha' : IsUnit (a - 1)) : n.Prime := by
  have h_pow {p : ℕ} (f : ZMod n →+* ZMod p) : f a ^ r = 1 := by
    rw [← map_pow, ha, map_one]
  have h_ne_one {p : ℕ} [Fact p.Prime] (f : ZMod n →+* ZMod p) : f a ≠ 1 := fun h =>
    (ha'.map f).ne_zero (by rw [map_sub, map_one, h, sub_self])
  have h_ne_zero {p : ℕ} [Fact p.Prime] (f : ZMod n →+* ZMod p) : f a ≠ 0 := fun h => by
    simpa [h, hr.ne_zero] using h_pow f
  have h_orderOf {p : ℕ} [Fact p.Prime] (f : ZMod n →+* ZMod p) : orderOf (f a) = r :=
    (hr.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (h_pow f))).resolve_left (mt orderOf_eq_one_iff.1 (h_ne_one f))
  have h_dvd {p : ℕ} [Fact p.Prime] (f : ZMod n →+* ZMod p) : r ∣ p - 1 :=
    h_orderOf f ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (h_ne_zero f))
  have h_lt {p : ℕ} [hp : Fact p.Prime] (h : p ∣ n) : r < p :=
    Nat.lt_of_le_pred hp.1.pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.1.one_lt) (h_dvd (ZMod.castHom h (ZMod p))))
  have h_lt_minFac : r < n.minFac := h_lt (hp := ⟨Nat.minFac_prime hn.ne'⟩) n.minFac_dvd
  show n.Prime
  exact Classical.byContradiction fun h' =>
    (((Nat.pow_lt_pow_left h_lt_minFac two_ne_zero).trans_le (Nat.minFac_sq_le_self (zero_lt_one.trans hn) h')).trans h).false

end Paclib
