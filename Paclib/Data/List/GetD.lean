/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.List.GetD`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem List.IsPrefix.getD_congr {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) (d : α) :
    l₂.getD i d = l₁.getD i d := by
  show l₂.getD i d = l₁.getD i d
  obtain ⟨t, rfl⟩ := h
  exact List.getD_append _ _ _ _ hi

/-- (A5: found 2 times in Anthropic ETH) -/
theorem List.mem_flatten_of_mem_getD_nil {α : Type*} {L : List (List α)} {i : ℕ} {a : α} (h : a ∈ L.getD i []) :
    a ∈ L.flatten := by
  have h_lt_length : i < L.length := by
    by_contra hi
    exact absurd (List.getD_eq_default L [] (not_lt.1 hi) ▸ h) List.not_mem_nil
  have h_getD_nil : L.getD i [] = L[i] := List.getD_eq_getElem L [] h_lt_length
  show a ∈ L.flatten
  exact List.mem_flatten_of_mem (List.getElem_mem h_lt_length) (h_getD_nil ▸ h)

end Paclib
