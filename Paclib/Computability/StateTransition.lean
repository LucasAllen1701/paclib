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
  have h_dom_of_eq_none (a : σ) (h_eq : f a = none) : (StateTransition.eval f a).Dom :=
    Part.dom_iff_mem.2 ⟨_, StateTransition.mem_eval.2 ⟨.refl, h_eq⟩⟩
  have h_dom_of_eq_some (n : ℕ) (ih : ∀ {a : σ}, (Option.bind · f)^[n + 1] (some a) = none → (StateTransition.eval f a).Dom) (a : σ)
      (h : (Option.bind · f)^[n + 1] (f a) = none) (b : σ) (h_eq : f a = some b) : (StateTransition.eval f a).Dom :=
    StateTransition.reaches_eval (.single h_eq) ▸ ih (h_eq ▸ h)
  have h_succ {n : ℕ} (ih : ∀ {a : σ}, (Option.bind · f)^[n + 1] (some a) = none → (StateTransition.eval f a).Dom) {a : σ}
      (h : (Option.bind · f)^[n + 1] (f a) = none) : (StateTransition.eval f a).Dom := by
    rcases h_eq : f a with _ | b
    · exact h_dom_of_eq_none a h_eq
    · exact h_dom_of_eq_some n ih a h b h_eq
  have h_dom_zero : ∀ {a : σ}, (Option.bind · f)^[0 + 1] (some a) = none → (StateTransition.eval f a).Dom :=
    fun h => Part.dom_iff_mem.2 ⟨_, StateTransition.mem_eval.2 ⟨.refl, h⟩⟩
  have h_mpr (n : ℕ) : ∀ {a : σ}, (Option.bind · f)^[n + 1] (some a) = none → (StateTransition.eval f a).Dom := by
    induction n with
    | zero => exact h_dom_zero
    | succ n ih => exact fun h => h_succ ih h
  have h_exists_of_mem {a' c : σ} (h : c ∈ f a') (ih : ∃ n, (Option.bind · f)^[n + 1] (some c) = none) :
      ∃ n, (Option.bind · f)^[n + 1] (some a') = none :=
    ih.elim fun n hn => ⟨n + 1, (congrArg (Option.bind · f)^[n + 1] (Option.mem_def.1 h)).trans hn⟩
  have h_mp {b : σ} (h : StateTransition.Reaches f a b) (hb : f b = none) : ∃ n, (Option.bind · f)^[n + 1] (some a) = none := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, hb⟩
    | head h _ ih => exact h_exists_of_mem h ih
  show (StateTransition.eval f a).Dom ↔ ∃ n, (Option.bind · f)^[n + 1] (some a) = none
  exact ⟨fun h => (Part.dom_iff_mem.1 h).elim fun _ hb => h_mp (StateTransition.mem_eval.1 hb).1 (StateTransition.mem_eval.1 hb).2,
    fun ⟨n, hn⟩ => h_mpr n hn⟩

end Paclib
