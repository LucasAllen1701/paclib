/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Tactic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Combinatorics.Young.YoungDiagram`.
-/

namespace Paclib

open _root_.YoungDiagram Finset
variable {μ ν : YoungDiagram} {c d : ℕ × ℕ}

/-- (crypto-notes: `YoungDiagram.ext_mem`) -/
theorem YoungDiagram.eq_of_mem_iff_mem (h : ∀ c, c ∈ μ ↔ c ∈ ν) : μ = ν := YoungDiagram.ext (Finset.ext h)

/-- (crypto-notes: `YoungDiagram.mem_of_le`) -/
theorem YoungDiagram.mem_of_le_of_mem (h : d ≤ c) (hc : c ∈ μ) : d ∈ μ := μ.isLowerSet h hc

/-- (crypto-notes: `YoungDiagram.eq_of_le_of_card_le`) -/
theorem YoungDiagram.eq_of_le_of_card_le_card (h : μ ≤ ν) (hc : ν.card ≤ μ.card) : μ = ν :=
  YoungDiagram.ext (eq_of_subset_of_card_le h hc)

/-- (crypto-notes: `YoungDiagram.notMem_of_card_eq_zero`) -/
theorem YoungDiagram.notMem_of_card_eq_zero (h : μ.card = 0) : c ∉ μ := fun hc => card_ne_zero_of_mem (s := μ.cells) hc h

/-- A diagram contains the rectangle that any of its cells spans. (crypto-notes: `YoungDiagram.succ_mul_succ_le_card`)
-/
theorem YoungDiagram.fst_add_one_mul_snd_add_one_le_card (h : c ∈ μ) : (c.1 + 1) * (c.2 + 1) ≤ μ.card := by
  rw [← card_range (c.1 + 1), ← card_range (c.2 + 1), ← card_product]
  refine Finset.card_le_card fun d hd => μ.isLowerSet ?_ h
  simpa [Prod.le_def, Nat.lt_succ_iff] using hd

/-- (crypto-notes: `YoungDiagram.add_lt_card`) -/
theorem YoungDiagram.fst_add_snd_lt_card (h : c ∈ μ) : c.1 + c.2 < μ.card := by
  nlinarith [YoungDiagram.fst_add_one_mul_snd_add_one_le_card h]

end Paclib
