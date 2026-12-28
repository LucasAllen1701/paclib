/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Option.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Option.Basic`.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 2 times in OpenAI VP ≠ VNP) -/
theorem Option.map_snd_eq_some_iff {α β : Type*} {o : Option (α × β)} {b : β} :
    o.map Prod.snd = some b ↔ ∃ a, o = some (a, b) := by
  simp

open _root_.Option in
/-- (Tau Ceti: `Option.unattach_bind`) -/
theorem Option.unattach_bind {α β : Type*} {q : β → Prop} (o : Option α)
    (f : α → Option {y // q y}) :
    (o.bind f).unattach = o.bind fun x => (f x).unattach := by
  cases o <;> simp

open _root_.Option in
/-- (Tau Ceti: `Option.unattach_inj`) -/
theorem Option.unattach_inj {α : Type*} {p : α → Prop} {o₁ o₂ : Option {x // p x}} :
    o₁.unattach = o₂.unattach ↔ o₁ = o₂ := by
  cases o₁ <;> cases o₂ <;> simp [Subtype.ext_iff]

open _root_.Option in
/-- (Tau Ceti: `Option.unattach_map`) -/
theorem Option.unattach_mk_map {α β : Type*} {q : β → Prop} (o : Option α)
    (g : α → β) (hg : ∀ x, q (g x)) :
    (o.map fun x => (⟨g x, hg x⟩ : {y // q y})).unattach = o.map g := by
  cases o <;> rfl

end Paclib
