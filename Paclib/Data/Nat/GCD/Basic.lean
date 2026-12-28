/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.GCD.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Nat in
/-- `q` is coprime to `q ^ N - 1`.
(Tau Ceti: `Nat.coprime_pow_sub_one`) -/
theorem Nat.coprime_pow_sub_one {q N : ℕ} (hq : q ≠ 0) (hN : N ≠ 0) : q.Coprime (q ^ N - 1) :=
  .of_dvd_left (dvd_pow_self q hN) <|
    (coprime_self_sub_right (one_le_pow N q (Nat.pos_of_ne_zero hq))).2 (coprime_one_right _)

end Paclib
