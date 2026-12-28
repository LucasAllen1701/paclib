/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Multiplicity`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Nat in
/-- The square of a prime divides `n !` exactly from `2 * p` on.
(Tau Ceti: `Nat.Prime.sq_dvd_factorial_iff`) -/
theorem Nat.Prime.sq_dvd_factorial_iff {p n : ℕ} (hp : p.Prime) : p ^ 2 ∣ n ! ↔ 2 * p ≤ n := by
  have h_two_mul_le : 2 * p ≤ p ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ hp.two_le
  have h_of_lt (hn : n < p ^ 2) : p ^ 2 ∣ n ! ↔ 2 * p ≤ n := by
    rw [hp.pow_dvd_factorial_iff (Nat.log_lt_of_lt_pow' two_ne_zero hn)]
    simp [Nat.le_div_iff_mul_le hp.pos]
  have h_of_le (hn : p ^ 2 ≤ n) : p ^ 2 ∣ n ! ↔ 2 * p ≤ n :=
    iff_of_true (Nat.dvd_factorial (pow_pos hp.pos 2) hn) (h_two_mul_le.trans hn)
  show p ^ 2 ∣ n ! ↔ 2 * p ≤ n
  rcases lt_or_ge n (p ^ 2) with hn | hn
  · exact h_of_lt hn
  · exact h_of_le hn

end Paclib
