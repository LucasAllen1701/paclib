/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finsupp.MonomialOrder`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- Adding a nonzero exponent makes a monomial larger.
(Tau Ceti: `MonomialOrder.toSyn_lt_toSyn_add`) -/
theorem MonomialOrder.toSyn_lt_toSyn_add {σ : Type*} (m : MonomialOrder σ) (k : σ →₀ ℕ) {s : σ →₀ ℕ} (hs : s ≠ 0) :
    m.toSyn k < m.toSyn (k + s) :=
  m.toSyn_strictMono (lt_add_of_pos_right k (pos_iff_ne_zero.mpr hs))

end Paclib
