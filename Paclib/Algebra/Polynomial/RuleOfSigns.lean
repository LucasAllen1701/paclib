/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Polynomial.RuleOfSigns`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

open _root_.Polynomial in
/-- (formal-conjectures: `signVariations_add_one_le_card_support`, there over `ℤ`) -/
theorem Polynomial.signVariations_add_one_le_card_support {R : Type*} [Semiring R] [LinearOrder R]
    {p : Polynomial R} (hp : p ≠ 0) : p.signVariations + 1 ≤ p.support.card := by
  have h_eq_zero {q : Polynomial R} (h : q.eraseLead = 0) : q.signVariations = 0 := by
    rw [← eraseLead_add_monomial_natDegree_leadingCoeff q, h, zero_add, signVariations_monomial]
  have h_of_eraseLead_eq_zero (k : ℕ) (q : R[X]) (h : q.eraseLead = 0) : q.signVariations + 1 ≤ k + 1 :=
    Nat.succ_le_succ ((h_eq_zero h).trans_le k.zero_le)
  have h_of_eraseLead_ne_zero (k : ℕ) (ih : ∀ {q : Polynomial R}, q ≠ 0 → q.support.card = k → q.signVariations + 1 ≤ k) (q : R[X])
      (hq : q.support.card = k + 1) (h : q.eraseLead ≠ 0) : q.signVariations + 1 ≤ k + 1 :=
    Nat.succ_le_succ ((signVariations_le_eraseLead_succ q).trans (ih h (card_support_eraseLead.trans (congrArg (· - 1) hq))))
  have h_step (k : ℕ) (ih : ∀ {q : Polynomial R}, q ≠ 0 → q.support.card = k → q.signVariations + 1 ≤ k) {q : Polynomial R}
      (hq : q.support.card = k + 1) : q.signVariations + 1 ≤ k + 1 := by
    by_cases h : q.eraseLead = 0
    · exact h_of_eraseLead_eq_zero k q h
    · exact h_of_eraseLead_ne_zero k ih q hq h
  have h_signVariations_add_one_nonpos : ∀ {q : Polynomial R}, q ≠ 0 → q.support.card = 0 → q.signVariations + 1 ≤ 0 :=
    fun hq h => absurd (card_support_eq_zero.1 h) hq
  have h_all (k : ℕ) : ∀ {q : Polynomial R}, q ≠ 0 → q.support.card = k → q.signVariations + 1 ≤ k := by
    induction k with
    | zero => exact h_signVariations_add_one_nonpos
    | succ k ih => exact fun _ h => h_step k ih h
  show p.signVariations + 1 ≤ p.support.card
  exact h_all _ hp rfl

end Paclib
