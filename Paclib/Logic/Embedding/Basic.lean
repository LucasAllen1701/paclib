/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Embedding.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Logic.Embedding.Basic`.
-/

namespace Paclib

open Function

/-- (crypto-notes: `Shared.Quantum.exists_trans_eq`) -/
theorem exists_trans_eq {ι κ μ : Type*} (u : μ ↪ ι) (w : κ ↪ ι) (h : ∀ m, u m ∈ Set.range w) : ∃ v : μ ↪ κ, v.trans w = u := by
  have h_injective (v : μ → κ) (hv : ∀ m, w (v m) = u m) : Injective v := fun a b e => u.injective (by rw [← hv, ← hv, e])
  show ∃ v : μ ↪ κ, v.trans w = u
  choose v hv using h
  exact ⟨⟨v, h_injective v hv⟩, Embedding.ext hv⟩

/-- Two sets of qubits can be joined along a common part. (crypto-notes: `Shared.Quantum.exists_glue`) -/
theorem exists_trans_eq_trans_inl {ι κ μ : Type*} (u : κ ↪ ι) (v : κ ↪ μ) : ∃ g : μ ↪ ι ⊕ μ, v.trans g = u.trans .inl := by
  have h_extend_inl_inr := v.injective.extend_apply (fun k => Sum.inl (u k)) Sum.inr
  have h_extend_inl_inr_eq_inr := extend_apply' (f := v) (fun k => Sum.inl (u k)) Sum.inr
  show ∃ g : μ ↪ ι ⊕ μ, v.trans g = u.trans Embedding.inl
  refine ⟨⟨extend v (fun k => .inl (u k)) .inr, fun a b => ?_⟩, Embedding.ext h_extend_inl_inr⟩
  rcases em (∃ k, v k = a) with ⟨k, rfl⟩ | ha <;> rcases em (∃ k, v k = b) with ⟨l, rfl⟩ | hb
  · simp [h_extend_inl_inr]
  · simp [h_extend_inl_inr, h_extend_inl_inr_eq_inr b hb]
  · simp [h_extend_inl_inr, h_extend_inl_inr_eq_inr a ha]
  · simp [h_extend_inl_inr_eq_inr a ha, h_extend_inl_inr_eq_inr b hb]

end Paclib
