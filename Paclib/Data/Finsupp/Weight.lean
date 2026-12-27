/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Data.Finsupp.Weight`.

## From the VP ≠ VNP and ETH projects

The lemmas marked "A5" generalize statements that repeat in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0. `docs/A5-library.md` says how they were chosen.
-/

namespace Paclib

open _root_.MvPolynomial
variable {σ : Type*}

/-- (crypto-notes: `Finsupp.sum_id_eq_sum`) -/
theorem Finsupp.sum_id [Fintype σ] (s : σ →₀ ℕ) : (s.sum fun _ e => e) = ∑ i, s i := s.degree_eq_sum

/-- (A5: found 3 times in Anthropic ETH) -/
theorem Finsupp.degree_sub_single_one_add_one {σ : Type*} {s : σ →₀ ℕ} {i : σ} (h : i ∈ s.support) :
    (s - Finsupp.single i 1).degree + 1 = s.degree := by
  have h_single_one_le : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h))
  have h2 : (s - Finsupp.single i 1 + Finsupp.single i 1).degree = s.degree := by rw [tsub_add_cancel_of_le h_single_one_le]
  show (s - Finsupp.single i 1).degree + 1 = s.degree
  simpa using h2

end Paclib
