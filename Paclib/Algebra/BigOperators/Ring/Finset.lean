/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Lemmas marked "crypto-notes" are adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd),
which is dual licensed, MIT or CC0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.

Adapted from https://github.com/constantterm/gln (commit 9924a35), Apache 2.0.
-/
import Paclib.Algebra.BigOperators.Intervals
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

## From gln

The lemmas marked "gln" are adapted from the folder `ForMathlib` of constantterm's gln, which is under the Apache 2.0 licence, as paclib is.
`docs/gln.md` says how they were chosen.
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

/-- If `s ^ n` commutes with `t`, then `s` commutes with the sum of `s ^ i * t * s ^ (n - i)` over `i < n`. For `s ^ n = 1` this is the
average of the conjugates of `t` by the powers of `s`, up to the factor `n`. (gln: `HerbrandQuotient.sum_pow_mul_mul_pow_comm`, for
`s ^ n = 1` in a ring) -/
theorem Commute.sum_range_pow_mul_mul_pow {R : Type*} [Semiring R] {s t : R} {n : ℕ} (h : Commute (s ^ n) t) :
    Commute s (∑ i ∈ Finset.range n, s ^ i * t * s ^ (n - i)) := by
  have h_left (i : ℕ) (_ : i ∈ Finset.range n) : s * (s ^ i * t * s ^ (n - i)) = s ^ (i + 1) * t * s ^ (n + 1 - (i + 1)) := by
    rw [Nat.add_sub_add_right, pow_succ', mul_assoc, mul_assoc, mul_assoc]
  have h_right (i : ℕ) (hi : i ∈ Finset.range n) : s ^ i * t * s ^ (n - i) * s = s ^ i * t * s ^ (n + 1 - i) := by
    rw [Nat.sub_add_comm (Finset.mem_range.1 hi).le, pow_succ, mul_assoc]
  have h_eq : s ^ n * t * s ^ (n + 1 - n) = s ^ 0 * t * s ^ (n + 1 - 0) := by
    rw [h.eq, mul_assoc, ← pow_add, Nat.add_sub_cancel' n.le_succ, pow_zero, one_mul, Nat.sub_zero]
  show Commute s (∑ i ∈ Finset.range n, s ^ i * t * s ^ (n - i))
  rw [commute_iff_eq, Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl h_right, Finset.sum_congr rfl h_left]
  exact Finset.sum_range_add_one_of_eq (f := fun i => s ^ i * t * s ^ (n + 1 - i)) h_eq

end Paclib
