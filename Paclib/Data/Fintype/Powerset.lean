/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.Finite
import Paclib.Data.Finset.SymmDiff
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Fintype.Powerset`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (Tau Ceti: `card_nonempty_finset`) -/
theorem Nat.card_subtype_nonempty {ι : Type*} :
    Nat.card {S : Finset ι // S.Nonempty} = 2 ^ Nat.card ι - 1 := by
  have h_fintype [Fintype ι] : Nat.card {S : Finset ι // S.Nonempty} = 2 ^ Nat.card ι - 1 := by
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp_rw [Finset.nonempty_iff_ne_empty]
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset]
  have h_finite [Finite ι] : Nat.card {S : Finset ι // S.Nonempty} = 2 ^ Nat.card ι - 1 := by
    cases nonempty_fintype ι
    exact h_fintype
  have h_injective : Function.Injective fun i : ι => (⟨{i}, Finset.singleton_nonempty i⟩ : {S : Finset ι // S.Nonempty}) :=
    fun a b h => by simpa using congrArg Subtype.val h
  have h_infinite_subtype [Infinite ι] : Infinite {S : Finset ι // S.Nonempty} := Infinite.of_injective _ h_injective
  have h_infinite [Infinite ι] : Nat.card {S : Finset ι // S.Nonempty} = 2 ^ Nat.card ι - 1 := by
    simp [Nat.card_eq_zero_of_infinite]
  show Nat.card {S : Finset ι // S.Nonempty} = 2 ^ Nat.card ι - 1
  cases finite_or_infinite ι
  · exact h_finite
  · exact h_infinite

open scoped symmDiff in
/-- Half of the subsets of a nonempty finite type have an even number of elements. The statement also covers the empty type.
(Tau Ceti: `TauCeti.card_even_card_finset`) -/
theorem Nat.card_subtype_even_card {ι : Type*} [Finite ι] : Nat.card {s : Finset ι // Even s.card} = 2 ^ (Nat.card ι - 1) := by
  classical
  have := Fintype.ofFinite ι
  have h_empty (h : IsEmpty ι) : Nat.card {s : Finset ι // Even s.card} = 2 ^ (Nat.card ι - 1) := by
    simp [Finset.eq_empty_of_isEmpty, Unique.instSubsingleton]
  have h_flip (i : ι) (s : Finset ι) : Even s.card ↔ ¬Even (s ∆ {i}).card := by
    simp [Paclib.Finset.even_card_symmDiff_iff]
  have h_eq (i : ι) : Nat.card {s : Finset ι // Even s.card} = Nat.card {s : Finset ι // ¬Even s.card} :=
    Nat.card_congr ((symmDiff_right_involutive ({i} : Finset ι)).toPerm.subtypeEquiv fun s => by simpa [symmDiff_comm] using h_flip i s)
  have h_add : Nat.card {s : Finset ι // Even s.card} + Nat.card {s : Finset ι // ¬Even s.card} = 2 ^ Nat.card ι := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _), Nat.card_eq_fintype_card, Fintype.card_finset, Nat.card_eq_fintype_card]
  have h_two_mul (i : ι) : 2 * 2 ^ (Nat.card ι - 1) = 2 ^ Nat.card ι := mul_pow_sub_one (Nat.card_pos_iff.2 ⟨⟨i⟩, inferInstance⟩).ne' 2
  have h_nonempty (i : ι) : Nat.card {s : Finset ι // Even s.card} = 2 ^ (Nat.card ι - 1) := by
    linarith [h_eq i, h_two_mul i]
  show Nat.card {s : Finset ι // Even s.card} = 2 ^ (Nat.card ι - 1)
  exact (isEmpty_or_nonempty ι).elim h_empty fun ⟨i⟩ => h_nonempty i

/-- (Tau Ceti: `TauCeti.card_odd_card_finset`) -/
theorem Nat.card_subtype_odd_card {ι : Type*} [Finite ι] [Nonempty ι] :
    Nat.card {s : Finset ι // Odd s.card} = 2 ^ (Nat.card ι - 1) := by
  classical
  have := Fintype.ofFinite ι
  have h_add : Nat.card {s : Finset ι // Even s.card} + Nat.card {s : Finset ι // Odd s.card} = 2 ^ Nat.card ι := by
    simp only [← Nat.not_even_iff_odd]
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _), Nat.card_eq_fintype_card, Fintype.card_finset, Nat.card_eq_fintype_card]
  have h_two_mul_two_pow_card_sub_one := mul_pow_sub_one (Nat.card_pos (α := ι)).ne' 2
  have h_add' : 2 ^ (Nat.card ι - 1) + Nat.card { s : Finset ι // Odd s.card } = 2 ^ Nat.card ι := by
    rwa [Nat.card_subtype_even_card] at h_add
  show Nat.card {s : Finset ι // Odd s.card} = 2 ^ (Nat.card ι - 1)
  omega

end Paclib
