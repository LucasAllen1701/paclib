/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.List.OfFn`.
-/

namespace Paclib

/-- (A5: found 2 times in OpenAI SAT) -/
theorem List.zipWith_ofFn_ofFn {α β γ : Type*} (f : α → β → γ) {n : ℕ} (a : Fin n → α) (b : Fin n → β) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn fun i => f (a i) (b i) := List.ext_getElem (by simp) (by simp)

/-- (A5: found 2 times in OpenAI SAT, OpenAI VP ≠ VNP) -/
theorem List.ofFn_eq_flatten {α : Type*} {m n : ℕ} (f : Fin (m * n) → α) :
    List.ofFn f = (List.ofFn fun i => List.ofFn fun j => f (finProdFinEquiv (i, j))).flatten :=
      (List.ofFn_mul f).trans (by simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm])

end Paclib
