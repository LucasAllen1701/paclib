/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.
-/
import Mathlib.Computability.StateTransition
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Computability.StateTransition`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- Running on from the end changes nothing. (formal-conjectures: `StateTransition.eval_get_eval`) -/
theorem StateTransition.eval_get_eval {σ : Type*} {f : σ → Option σ} {a : σ} (h : (StateTransition.eval f a).Dom) :
    StateTransition.eval f ((StateTransition.eval f a).get h) = StateTransition.eval f a :=
  (Part.eq_of_mem h (StateTransition.mem_eval.2 ⟨.refl, (StateTransition.mem_eval.1 (Part.get_mem h)).2⟩)).symm

/-- (formal-conjectures: `StateTransition.eval_dom_iff`) -/
theorem StateTransition.dom_eval_iff {σ : Type*} {f : σ → Option σ} {a : σ} :
    (StateTransition.eval f a).Dom ↔ ∃ n, (Option.bind · f)^[n + 1] (some a) = none := by
  have h_mpr (n : ℕ) : ∀ {a : σ}, (Option.bind · f)^[n + 1] (some a) = none → (StateTransition.eval f a).Dom := by
    induction n with
    | zero => exact fun h => Part.dom_iff_mem.2 ⟨_, StateTransition.mem_eval.2 ⟨.refl, h⟩⟩
    | succ n ih =>
      intro a h
      rcases h_eq : f a with _ | b
      · exact Part.dom_iff_mem.2 ⟨_, StateTransition.mem_eval.2 ⟨.refl, h_eq⟩⟩
      · rw [StateTransition.reaches_eval (.single h_eq)]
        exact ih (by rw [Function.iterate_succ_apply, Option.bind_some, h_eq] at h; exact h)
  have h_mp (h : (StateTransition.eval f a).Dom) : ∃ n, (Option.bind · f)^[n + 1] (some a) = none := by
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 h
    obtain ⟨h_reaches, h_none⟩ := StateTransition.mem_eval.1 hb
    induction h_reaches using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, h_none⟩
    | @head a c hac _ ih =>
      obtain ⟨n, hn⟩ := ih (StateTransition.reaches_eval (.single hac) ▸ h) (StateTransition.reaches_eval (.single hac) ▸ hb)
      exact ⟨n + 1, by rw [Function.iterate_succ_apply, Option.bind_some, Option.mem_def.1 hac]; exact hn⟩
  show (StateTransition.eval f a).Dom ↔ ∃ n, (Option.bind · f)^[n + 1] (some a) = none
  exact ⟨h_mp, fun ⟨n, hn⟩ => h_mpr n hn⟩

end Paclib
