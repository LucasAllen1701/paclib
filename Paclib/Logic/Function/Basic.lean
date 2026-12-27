/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Logic.Function.Basic`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem Function.ne_of_not_exists_eq {α β : Type*} {f : α → β} {b : β} (h : ¬∃ a, f a = b) (a : α) : b ≠ f a :=
  fun h' => h ⟨a, h'.symm⟩

/-- (A5: 4 statements, found 15 times in OpenAI SAT) -/
theorem Function.extend_eq {α β γ : Type*} {f : α → β} {g : α → γ} {e t : β → γ} (h : ∀ a, t (f a) = g a)
    (h' : ∀ b, (¬∃ a, f a = b) → t b = e b) : Function.extend f g e = t := by
  classical
  have h_extend_of_exists (b : β) (hb : ∃ a, f a = b) : Function.extend f g e b = t b := by
    rw [Function.extend_def, dite_eq_left hb, ← h, hb.choose_spec]
  have h_extend_of_not_exists (b : β) (hb : ¬∃ a, f a = b) : Function.extend f g e b = t b := by
    rw [Function.extend_apply' _ _ _ hb, h' b hb]
  show Function.extend f g e = t
  ext b
  by_cases hb : ∃ a, f a = b
  · exact h_extend_of_exists b hb
  · exact h_extend_of_not_exists b hb

end Paclib
