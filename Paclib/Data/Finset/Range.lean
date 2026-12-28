/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finset.Range
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finset.Range`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset in
/-- (Tau Ceti: `Finset.filter_range_mul_le`) -/
theorem Finset.filter_mul_le_range {h c m : ℕ} (hc : 0 < c) :
    (range h).filter (fun s => c * s ≤ m) = range (min h (m / c + 1)) := by
  ext s
  simp only [mem_filter, mem_range, lt_min_iff, Nat.lt_succ_iff,
    Nat.le_div_iff_mul_le hc, Nat.mul_comm c]

end Paclib
