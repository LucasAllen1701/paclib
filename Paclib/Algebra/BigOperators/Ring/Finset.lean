/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Lemmas marked "crypto-notes" are adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd),
which is dual licensed, MIT or CC0.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.BigOperators.Ring.Finset`.

## From the crypto-notes library

`docs/crypto-notes.md` says how the lemmas marked "crypto-notes" were chosen.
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

end Paclib
