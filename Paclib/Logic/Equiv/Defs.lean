/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Logic.Equiv.Defs`.
-/

namespace Paclib

/-- (A5: found 2 times in OpenAI SAT) -/
theorem Equiv.extend_eq_symm {α β γ : Type*} (e : α ≃ β) (f : α → γ) (g : β → γ) :
    Function.extend e f g = fun b => f (e.symm b) :=
  funext fun b => (congrArg _ (e.apply_symm_apply b).symm).trans (e.injective.extend_apply f g _)

end Paclib
