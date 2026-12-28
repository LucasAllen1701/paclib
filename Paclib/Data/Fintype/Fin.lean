/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Fintype.Fin`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset in
/-- At most `j` members of a set in `Fin n` lie below `j`.
(Tau Ceti: `Finset.card_filter_val_lt_le`) -/
theorem Finset.card_filter_val_lt_le {n : ℕ} (S : Finset (Fin n)) (j : ℕ) : #{s ∈ S | s.val < j} ≤ j :=
  calc #{s ∈ S | s.val < j} ≤ #{s : Fin n | s.val < j} :=
        card_le_card (filter_subset_filter _ (subset_univ S))
    _ = min n j := Fin.card_filter_val_lt
    _ ≤ j := min_le_right n j

end Paclib
