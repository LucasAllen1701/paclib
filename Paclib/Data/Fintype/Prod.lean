/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Fintype.Prod`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem Fintype.card_prod_le_sq {α : Type*} [Fintype α] {n : ℕ} (h : Fintype.card α ≤ n) :
    Fintype.card (α × α) ≤ n ^ 2 := by
  rw [Fintype.card_prod, sq]
  exact Nat.mul_le_mul h h

/-- (A5: 2 statements, found 4 times in Anthropic ETH) -/
theorem Finset.two_mul_card_filter_lt_add_card {α : Type*} [Fintype α] [LinearOrder α] :
    2 * (Finset.univ.filter fun p : α × α => p.1 < p.2).card + Fintype.card α = Fintype.card α ^ 2 := by
  have h_card_filter_snd_lt_fst_univ : (Finset.univ.filter fun p : α × α => p.2 < p.1).card = (Finset.univ.filter fun p : α × α => p.1 < p.2).card :=
    Finset.card_equiv (Equiv.prodComm α α) (by simp)
  have h_card_filter_fst_eq_snd_univ : (Finset.univ.filter fun p : α × α => p.1 = p.2).card = Fintype.card α :=
    (Finset.card_bij (fun a _ => (a, a)) (by simp) (by simp) (by simp)).symm
  have h3 : (Finset.univ.filter fun p : α × α => ¬p.1 < p.2).card = (Finset.univ.filter fun p : α × α => p.1 = p.2).card +
      (Finset.univ.filter fun p : α × α => p.2 < p.1).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun p _ h => h.not_gt), ← Finset.filter_or]
    exact congrArg Finset.card (Finset.filter_congr fun p _ => by rw [not_lt, le_iff_eq_or_lt, eq_comm])
  have h4 : (Finset.univ.filter fun p : α × α => p.1 < p.2).card + (Finset.univ.filter fun p : α × α =>
      ¬p.1 < p.2).card = Fintype.card α ^ 2 :=
    (Finset.card_filter_add_card_filter_not _).trans (by rw [Finset.card_univ, Fintype.card_prod, sq])
  show 2 * (Finset.univ.filter fun p : α × α => p.1 < p.2).card + Fintype.card α = Fintype.card α ^ 2
  omega

end Paclib
