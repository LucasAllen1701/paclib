/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Logic.Function.Basic`.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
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

open _root_.Function in
/-- A retract of a bijective function is bijective.
(Tau Ceti: `Function.bijective_of_retract`) -/
theorem Function.bijective_of_retract {A B A' B' : Type*} {Φ : A → B} {Φ' : A' → B'} {a : A → A'}
    {c : A' → A} {b : B → B'} {d : B' → B} (hΦ' : Bijective Φ')
    (ha : ∀ z, Φ' (a z) = b (Φ z)) (hb : ∀ z, Φ (c z) = d (Φ' z)) (hc : LeftInverse c a)
    (hd : LeftInverse d b) : Bijective Φ :=
  ⟨fun z z' h => by rw [← hc z, ← hc z', hΦ'.1 ((ha z).trans (h ▸ (ha z').symm))],
    fun g => by
      obtain ⟨z, hz⟩ := hΦ'.2 (b g)
      exact ⟨c z, by rw [hb, hz, hd]⟩⟩

open _root_.Function in
/-- (Tau Ceti: `Function.Injective.extend_comp_extend`) -/
theorem Function.Injective.extend_comp_extend {α β γ δ : Type*} {f₁₂ : α → β} {f₂₃ : β → γ}
    (h : Function.Injective f₂₃) (g : α → δ) (e' : γ → δ) :
    extend (f₂₃ ∘ f₁₂) g e' = extend f₂₃ (extend f₁₂ g (e' ∘ f₂₃)) e' := by
  classical
  have hpred (k : β) : (fun a => f₂₃ (f₁₂ a) = f₂₃ k) = fun a => f₁₂ a = k := funext fun a => propext h.eq_iff
  have h_extend_congr (k : β) (hx : ∃ a, f₁₂ a = k) : extend (fun x => f₂₃ (f₁₂ x)) g e' (f₂₃ k) = extend f₁₂ g (fun x => e' (f₂₃ x)) k := by
    rw [extend_def, extend_def]
    simp only [hx, dite_true, hpred k]
  have h_extend_eq_extend (k : β) (hx : ¬∃ a, f₁₂ a = k) : extend (fun x => f₂₃ (f₁₂ x)) g e' (f₂₃ k) = extend f₁₂ g (fun x => e' (f₂₃ x)) k := by
    rw [extend_apply' _ _ _ hx,
      extend_apply' _ _ _ (fun ⟨a, ha⟩ => hx ⟨a, h.eq_iff.1 ha⟩)]
  have h_extend_eq_extend_extend (k : β) : extend (fun x => f₂₃ (f₁₂ x)) g e' (f₂₃ k) = extend f₂₃ (extend f₁₂ g fun x => e' (f₂₃ x)) e' (f₂₃ k) := by
    rw [h.extend_apply]
    by_cases hx : ∃ a, f₁₂ a = k
    · exact h_extend_congr k hx
    · exact h_extend_eq_extend k hx
  have h_extend_of_exists_eq (x : γ) (hk : ∃ k, f₂₃ k = x) :
      extend (fun x => f₂₃ (f₁₂ x)) g e' x = extend f₂₃ (extend f₁₂ g fun x => e' (f₂₃ x)) e' x := by
    obtain ⟨k, rfl⟩ := hk
    exact h_extend_eq_extend_extend k
  have h_extend_of_not_exists_eq (x : γ) (hk : ¬∃ k, f₂₃ k = x) :
      extend (fun x => f₂₃ (f₁₂ x)) g e' x = extend f₂₃ (extend f₁₂ g fun x => e' (f₂₃ x)) e' x := by
    rw [extend_apply' _ _ _ hk, extend_apply' _ _ _ (fun ⟨a, ha⟩ => hk ⟨_, ha⟩)]
  show extend (f₂₃ ∘ f₁₂) g e' = extend f₂₃ (extend f₁₂ g (e' ∘ f₂₃)) e'
  funext x
  simp only [Function.comp_def]
  by_cases hk : ∃ k, f₂₃ k = x
  · exact h_extend_of_exists_eq x hk
  · exact h_extend_of_not_exists_eq x hk

open _root_.Function in
/-- (Tau Ceti: `Function.update_id_apply_eq_iff`) -/
theorem Function.update_id_apply_eq_iff {α : Type*} [DecidableEq α] {a b : α} {x : α} : update id b a x = a ↔ x = a ∨ x = b := by
  rw [update_apply]
  split_ifs with h <;> simp [h]

open _root_.Function in
/-- (Tau Ceti: `Function.comp_update_id_eq_self_iff`) -/
theorem Function.comp_update_id_eq_self_iff {α : Type*} [DecidableEq α] {a b : α} {β : Sort*} {x : α → β} :
    x ∘ update id b a = x ↔ x a = x b := by
  rw [comp_update, comp_id, update_eq_self_iff]

end Paclib
