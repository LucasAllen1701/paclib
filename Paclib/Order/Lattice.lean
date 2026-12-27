/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Order.Lattice
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Order.Lattice`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem le_left_of_lt_min {α : Type*} [LinearOrder α] {a b c : α} (h : a < min b c) : a ≤ b := (lt_min_iff.1 h).1.le

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem le_of_max_max_le {α : Type*} [LinearOrder α] {a b c k : α} (h : max a (max b c) ≤ k) : b ≤ k :=
  (le_max_left b c).trans ((le_max_right a _).trans h)

end Paclib
