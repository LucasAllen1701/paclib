/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finsupp.Option
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finsupp.Option`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finsupp in
/-- A product of powers over `f.optionElim n` splits off the factor at `none`.
(Tau Ceti: `Finsupp.prod_pow_optionElim`) -/
@[to_additive /-- A sum of multiples over `f.optionElim n` splits off the summand at `none`. -/]
theorem Finsupp.prod_pow_optionElim {α N : Type*} [CommMonoid N] (c : Option α → N) (n : ℕ)
    (f : α →₀ ℕ) :
    (f.optionElim n).prod (c · ^ ·) = c none ^ n * f.prod (fun i k => c (Option.some i) ^ k) := by
  rw [prod_option_index _ _ (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _,
    optionElim_apply_none, some_optionElim]

end Paclib
