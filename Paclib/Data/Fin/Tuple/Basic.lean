/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2026 Christian Reitwiessner.
-/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Fin.Tuple.Basic`.

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 4 times in OpenAI SAT, OpenAI VP ≠ VNP) -/
theorem Fin.update_append_castAdd {m n : ℕ} {α : Type*} (f : Fin m → α) (g : Fin n → α) (i : Fin m) (x : α) :
    Function.update (Fin.append f g) (Fin.castAdd n i) x = Fin.append (Function.update f i x) g := by
  have h_update_append_castAdd_castAdd : ∀ j, Function.update (Fin.append f g) (Fin.castAdd n i) x (Fin.castAdd n j) =
      Fin.append (Function.update f i x) g (Fin.castAdd n j) :=
    fun j => by simp [Function.update_apply]
  have h_update_append_castAdd_natAdd : ∀ j, Function.update (Fin.append f g) (Fin.castAdd n i) x (Fin.natAdd m j) =
      Fin.append (Function.update f i x) g (Fin.natAdd m j) :=
    fun j => by rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)), Fin.append_right, Fin.append_right]
  show Function.update (Fin.append f g) (Fin.castAdd n i) x = Fin.append (Function.update f i x) g
  exact funext fun j => Fin.addCases h_update_append_castAdd_castAdd h_update_append_castAdd_natAdd j

/-- (A5: found 4 times in OpenAI SAT, OpenAI VP ≠ VNP) -/
theorem Fin.update_append_natAdd {m n : ℕ} {α : Type*} (f : Fin m → α) (g : Fin n → α) (i : Fin n) (x : α) :
    Function.update (Fin.append f g) (Fin.natAdd m i) x = Fin.append f (Function.update g i x) := by
  have h_update_append_natAdd_castAdd : ∀ j, Function.update (Fin.append f g) (Fin.natAdd m i) x (Fin.castAdd n j) =
      Fin.append f (Function.update g i x) (Fin.castAdd n j) :=
    fun j => by rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)), Fin.append_left, Fin.append_left]
  have h_update_append_natAdd_natAdd : ∀ j, Function.update (Fin.append f g) (Fin.natAdd m i) x (Fin.natAdd m j) =
      Fin.append f (Function.update g i x) (Fin.natAdd m j) :=
    fun j => by simp [Function.update_apply]
  show Function.update (Fin.append f g) (Fin.natAdd m i) x = Fin.append f (Function.update g i x)
  exact funext fun j => Fin.addCases h_update_append_natAdd_castAdd h_update_append_natAdd_natAdd j

/-- (CSLib: `castAdd_ne_natAdd`) -/
theorem Fin.castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j :=
  Fin.ne_of_lt ((Fin.castAdd_lt n i).trans_le (Nat.le_add_right m j))

/-- (CSLib: `comp_append`) -/
theorem Fin.comp_append {α β : Type*} {m n : ℕ} (f : α → β) (a : Fin m → α) (b : Fin n → α) :
    f ∘ Fin.append a b = Fin.append (f ∘ a) (f ∘ b) :=
  funext fun i => Fin.addCases (fun _ => by simp) (fun _ => by simp) i

end Paclib
