/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Computability.TuringMachine.Computable

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Computability.TuringMachine.Computable`.
-/

namespace Paclib

open _root_.Turing Function
variable (tm : FinTM2)

/-- (crypto-notes: `Complexity.initList_eq`) -/
theorem Turing.initList_def (l : List (tm.Γ tm.k₀)) :
    initList tm l = ⟨some tm.main, tm.initialState, update (fun _ => []) tm.k₀ l⟩ :=
  congrArg _ (funext fun k => by by_cases e : k = tm.k₀ <;> [subst e; skip] <;> simp [*])

/-- (crypto-notes: `Complexity.haltList_stk`) -/
theorem Turing.stk_haltList_k₁ (l : List (tm.Γ tm.k₁)) : (haltList tm l).stk tm.k₁ = l := by simp [haltList]

end Paclib
