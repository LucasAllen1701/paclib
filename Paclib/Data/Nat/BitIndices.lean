/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.BitIndices`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Nat in
/-- The positions of the binary ones of `n`, as a filtered range.
(Tau Ceti: `Nat.bitIndices_eq_filter_range`) -/
theorem Nat.bitIndices_eq_filter_range (n : ℕ) :
    n.bitIndices = (List.range n).filter n.testBit := by
  apply bitIndices_sorted.eq_of_mem_iff ((List.sortedLT_range n).pairwise.filter _ |>.sortedLT)
  intro i
  simp only [mem_bitIndices, List.mem_filter, List.mem_range]
  exact ⟨fun h => ⟨(i.lt_two_pow_self.trans_le (ge_two_pow_of_testBit h)), h⟩,
    fun h => h.2⟩

end Paclib
