/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Data.Fintype.BigOperators

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Data.Fintype.BigOperators`.
-/

namespace Paclib

open Finset

/-- (crypto-notes: `Shared.Quantum.sum_oneQubit`) -/
theorem sum_funUnique {R : Type*} [AddCommMonoid R] (f : (Fin 1 → Bool) → R) :
    ∑ x, f x = f (fun _ => false) + f fun _ => true := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]; rfl

/-- (crypto-notes: `Shared.Quantum.sum_sumElim`) -/
theorem sum_sumElim {ι κ γ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype γ] [AddCommMonoid R]
    (f : (ι ⊕ κ → γ) → R) : ∑ z, f z = ∑ x, ∑ v, f (Sum.elim x v) := by
  rw [← (Equiv.sumArrowEquivProdArrow ι κ γ).symm.sum_comp, Fintype.sum_prod_type]; rfl

end Paclib
