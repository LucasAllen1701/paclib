/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.List.Basic`.
-/

namespace Paclib

/-- (A5: found 6 times in OpenAI SAT) -/
theorem List.any_false {α : Type*} (l : List α) : (l.any fun _ => false) = false := by simp

/-- (A5: found 4 times in OpenAI SAT) -/
theorem List.exists_map_eq {α β : Type*} {f : α → β} {l : List β} (h : ∀ b ∈ l, ∃ a, f a = b) :
    ∃ l' : List α, l'.map f = l :=
  (Set.range_list_map f).ge h

/-- (A5: found 2 times in OpenAI SAT) -/
theorem List.replicate_eq_replicate_iff {α : Type*} {n : ℕ} {i j : Fin n} (a : α) :
    List.replicate i a = List.replicate j a ↔ i = j := by
  simp [Fin.ext_iff]

/-- (A5: found 2 times in OpenAI SAT) -/
theorem List.lookup_cons_prodMk_of_ne {α β : Type*} [BEq α] [LawfulBEq α] {k a : α} (h : k ≠ a) (b : β) (l : List (α × β)) :
    List.lookup a ((k, b) :: l) = List.lookup a l := by
  rw [List.lookup_cons, beq_eq_false_iff_ne.2 h.symm]

/-- (A5: 2 statements, found 4 times in OpenAI SAT, OpenAI VP ≠ VNP) -/
theorem List.replicate_append_cons {α : Type*} (n : ℕ) (a : α) (l : List α) :
    List.replicate n a ++ a :: l = a :: (List.replicate n a ++ l) := by
  have h_replicate_add_one_append_cons (n : ℕ) (ih : List.replicate n a ++ a :: l = a :: (List.replicate n a ++ l)) :
      List.replicate (n + 1) a ++ a :: l = a :: (List.replicate (n + 1) a ++ l) := by
    simp [List.replicate_succ, ih]
  show List.replicate n a ++ a :: l = a :: (List.replicate n a ++ l)
  induction n with
  | zero => rfl
  | succ n ih => exact h_replicate_add_one_append_cons n ih

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem List.take_append_append_of_length_eq {α : Type*} {n : ℕ} {l₁ : List α} (h : l₁.length = n) (l₂ l₃ : List α) :
    (l₁ ++ l₂ ++ l₃).take n = l₁ := by
  subst h; simp

/-- (A5: found 2 times in OpenAI SAT) -/
theorem List.foldl_headD_or {α : Type*} (l : List α) (p : α → Bool) (b : Bool) :
    l.foldl (fun w a => [w.headD false || p a]) [b] = [b || l.any p] := by
  have h_foldl_headD_or_nil (b : Bool) :
      ([] : List α).foldl (fun w a => [w.headD false || p a]) [b] = [b || ([] : List α).any p] := by
    simp
  have h_cons (a : α) (l : List α) (ih : ∀ b, l.foldl (fun w a => [w.headD false || p a]) [b] = [b || l.any p])
      (b : Bool) : (a :: l).foldl (fun w a => [w.headD false || p a]) [b] = [b || (a :: l).any p] :=
    (ih (b || p a)).trans (by rw [List.any_cons, Bool.or_assoc])
  show l.foldl (fun w a => [w.headD false || p a]) [b] = [b || l.any p]
  induction l generalizing b with
  | nil => exact h_foldl_headD_or_nil b
  | cons a l ih => exact h_cons a l ih b

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem List.decide_drop_length_sub_ne_nil {α : Type*} {l : List α} {j : ℕ} (hj : j ≤ l.length) :
    decide (l.drop (l.length - j) ≠ []) = decide (0 < j) := by
  simp only [ne_eq, List.drop_eq_nil_iff, decide_eq_decide]; omega

/-- (A5: found 2 times in OpenAI SAT) -/
theorem List.length_ite_le {α : Type*} (p : Prop) [Decidable p] {l l' : List α} {n : ℕ} (h : l.length ≤ n)
    (h' : l'.length ≤ n) :
    (if p then l else l').length ≤ n := by
  split_ifs <;> assumption

end Paclib
