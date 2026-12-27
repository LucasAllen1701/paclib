/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Algebra.BigOperators.Group.List.Basic`.

## From the VP ≠ VNP and ETH projects

The lemmas marked "A5" generalize statements that repeat in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0. `docs/A5-library.md` says how they were chosen.
-/

namespace Paclib

/-- (crypto-notes: `ProofSystems.sum_map_one`) -/
theorem List.sum_map_one {α : Type*} (l : List α) : (l.map fun _ => 1).sum = l.length := by
  simp

/-- (A5: found 2 times in OpenAI SAT) -/
theorem List.length_flatMap_of_length_eq {α β : Type*} {l : List α} {f : α → List β} {c : ℕ}
    (h : ∀ a ∈ l, (f a).length = c) :
    (l.flatMap f).length = l.length * c := by
  rw [List.length_flatMap, List.map_congr_left h, List.map_const', List.sum_replicate, smul_eq_mul]

/-- (A5: 2 statements, found 5 times in OpenAI SAT) -/
theorem List.length_flatten_of_length_eq {α : Type*} {L : List (List α)} {c : ℕ} (h : ∀ l ∈ L, l.length = c) :
    L.flatten.length = L.length * c := by
  rw [List.length_flatten, List.map_congr_left h, List.map_const', List.sum_replicate, smul_eq_mul]

/-- (A5: found 2 times in Anthropic ETH) -/
theorem List.sum_map_flatMap {α β M : Type*} [AddMonoid M] (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  have h_sum_map_flatMap_nil : ((([] : List α).flatMap g).map f).sum = (([] : List α).map fun a => ((g a).map f).sum).sum := by
    simp
  have h_sum_map_flatMap_cons (a : α) (l : List α) (ih : ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum) :
      (((a :: l).flatMap g).map f).sum = ((a :: l).map fun a => ((g a).map f).sum).sum := by
    simp [ih]
  show ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum
  induction l with
  | nil => exact h_sum_map_flatMap_nil
  | cons a l ih => exact h_sum_map_flatMap_cons a l ih

/-- (A5: found 2 times in OpenAI SAT) -/
theorem List.sum_map_product {α β M : Type*} [AddMonoid M] (l : List α) (l' : List β) (f : α × β → M) :
    ((l.product l').map f).sum = (l.map fun a => (l'.map fun b => f (a, b)).sum).sum :=
      (List.sum_map_flatMap l _ f).trans (by simp [Function.comp_def])

end Paclib
