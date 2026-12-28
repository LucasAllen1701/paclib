/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Lemmas marked "crypto-notes" are adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd),
which is dual licensed, MIT or CC0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.BigOperators.Ring.Finset`.

## From the crypto-notes library

`docs/crypto-notes.md` says how the lemmas marked "crypto-notes" were chosen.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Finset.sum_powerset_const_pow_card {α R : Type*} [CommSemiring R] (s : Finset α) (x : R) :
    ∑ t ∈ s.powerset, x ^ t.card = (x + 1) ^ s.card := by
  simpa using (Finset.sum_pow_mul_eq_add_pow x 1 s)

open _root_.Finset in
/-- (crypto-notes: `Fintype.sum_sq_sub_const`) -/
theorem Fintype.sum_univ_sq_sub {ι R : Type*} [Fintype ι] [CommRing R] (f : ι → R) (a : R) :
    ∑ i, (f i - a) ^ 2 = ∑ i, f i ^ 2 - 2 * (∑ i, f i) * a + Fintype.card ι * a ^ 2 := by
  simp [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]

open _root_.Finset in
/-- (Tau Ceti: `Finset.sum_Icc_neg_one_pow_card_sub_card_left`, there for `c = -1`) -/
theorem Finset.sum_Icc_const_pow_card_sub_card {α R : Type*} [DecidableEq α] [CommSemiring R] {s t : Finset α} (h : s ⊆ t) (c : R) :
    ∑ u ∈ Icc s t, c ^ (#u - #s) = (c + 1) ^ (#t - #s) := by
  have h_disjoint {u : Finset α} (hu : u ∈ (t \ s).powerset) : Disjoint s u := disjoint_sdiff.mono_right (mem_powerset.1 hu)
  show ∑ u ∈ Icc s t, c ^ (#u - #s) = (c + 1) ^ (#t - #s)
  rw [Icc_eq_image_powerset h, sum_image fun u hu v hv huv => by
    rw [← union_sdiff_cancel_left (h_disjoint hu), huv, union_sdiff_cancel_left (h_disjoint hv)],
    sum_congr rfl fun u hu => by rw [card_union_of_disjoint (h_disjoint hu), Nat.add_sub_cancel_left],
    ← card_sdiff_of_subset h]
  simpa using (sum_pow_mul_eq_add_pow c 1 (t \ s))

end Paclib
