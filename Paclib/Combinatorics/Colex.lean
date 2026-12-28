/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Combinatorics.Colex`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Nat in
/-- The binary ones of `∑ j ∈ s, 2 ^ j` are at the positions in `s`.
(Tau Ceti: `Nat.testBit_sum_two_pow`) -/
theorem Nat.testBit_sum_two_pow (s : Finset ℕ) (i : ℕ) :
    (∑ j ∈ s, 2 ^ j).testBit i = decide (i ∈ s) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← mem_bitIndices, ← List.mem_toFinset,
    Finset.toFinset_bitIndices_sum_two_pow]

open _root_.Finset in
/-- The bitwise "or" goes to the union.
(Tau Ceti: `Finset.equivBitIndices_lor`) -/
theorem Finset.equivBitIndices_or (m n : ℕ) :
    equivBitIndices (m ||| n) = equivBitIndices m ∪ equivBitIndices n := by
  ext x
  simp

open _root_.Finset in
/-- The bitwise "and" goes to the intersection.
(Tau Ceti: `Finset.equivBitIndices_land`) -/
theorem Finset.equivBitIndices_and (m n : ℕ) :
    equivBitIndices (m &&& n) = equivBitIndices m ∩ equivBitIndices n := by
  ext x
  simp

open _root_.Finset in
/-- The bitwise difference goes to the difference of sets.
(Tau Ceti: `Finset.equivBitIndices_ldiff`) -/
theorem Finset.equivBitIndices_ldiff (m n : ℕ) :
    equivBitIndices (Nat.ldiff m n) = equivBitIndices m \ equivBitIndices n := by
  ext x
  simp [Nat.testBit_ldiff]

open _root_.Finset in
/-- Inserting `x` into a set of positions sets the bit `x`.
(Tau Ceti: `Finset.equivBitIndices_symm_insert`) -/
theorem Finset.equivBitIndices_symm_insert (x : ℕ) (D : Finset ℕ) :
    equivBitIndices.symm (insert x D) = equivBitIndices.symm D ||| 2 ^ x := by
  apply equivBitIndices.injective
  ext y
  simp [Nat.testBit_two_pow, eq_comm (a := x), or_comm, Paclib.Nat.testBit_sum_two_pow]

end Paclib
