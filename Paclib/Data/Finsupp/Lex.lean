/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finsupp.Lex
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finsupp.Lex`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finsupp in
/-- The lexicographic order compares the first entries, and then the rest.
(Tau Ceti: `Finsupp.toLex_cons_lt_toLex_cons_iff`) -/
theorem Finsupp.toLex_cons_lt_toLex_cons_iff {n : ℕ} {M : Type*} [Zero M] [LT M] {x y : M} {s t : Fin n →₀ M} :
    toLex (cons x s) < toLex (cons y t) ↔ x < y ∨ x = y ∧ toLex s < toLex t := by
  simp only [Lex.lt_iff, ofLex_toLex]
  exact Fin.pi_lex_lt_cons_cons (α := fun _ => M) (s := fun {_} => (· < ·))

open _root_.Finsupp in
/-- A strictly monotone change of the index keeps the strict lexicographic order.
(Tau Ceti: `Finsupp.toLex_mapDomain_lt_toLex_mapDomain_iff`) -/
theorem Finsupp.toLex_mapDomain_lt_toLex_mapDomain_iff {α β M : Type*} [LinearOrder α] [Preorder β]
    [AddCommMonoid M] [Preorder M] {f : α → β} (hf : StrictMono f) {x y : α →₀ M} :
    toLex (mapDomain f x) < toLex (mapDomain f y) ↔ toLex x < toLex y := by
  have h_mem_range (k : β) (hlt : (mapDomain f x) k < (mapDomain f y) k) : k ∈ Set.range f := by
    by_contra h
    simp [mapDomain_of_notMem_range _ _ h] at hlt
  have h_exists_of_apply (i : α) (hk : ∀ j < f i, (mapDomain f x) j = (mapDomain f y) j) (hlt : (mapDomain f x) (f i) < (mapDomain f y) (f i)) :
      ∃ i, (∀ j < i, x j = y j) ∧ x i < y i := by
    refine ⟨i, fun j hj => ?_, by simpa [hf.injective] using hlt⟩
    simpa [hf.injective] using hk (f j) (hf hj)
  have h_exists (k : β) (hk : ∀ j < k, (mapDomain f x) j = (mapDomain f y) j) (hlt : (mapDomain f x) k < (mapDomain f y) k) :
      ∃ i, (∀ j < i, x j = y j) ∧ x i < y i := by
    obtain ⟨i, rfl⟩ := h_mem_range k hlt
    exact h_exists_of_apply i hk hlt
  have h_mp :
      (∃ i, (∀ j < i, (mapDomain f x) j = (mapDomain f y) j) ∧ (mapDomain f x) i < (mapDomain f y) i) →
        ∃ i, (∀ j < i, x j = y j) ∧ x i < y i := by
    rintro ⟨k, hk, hlt⟩
    exact h_exists k hk hlt
  have h_mapDomain_apply (i : α) (hi : ∀ j < i, x j = y j) (l : β) (hl : l < f i) (h : l ∈ Set.range f) :
      (mapDomain f x) l = (mapDomain f y) l := by
    obtain ⟨j, rfl⟩ := h
    simpa [hf.injective] using hi j (hf.lt_iff_lt.1 hl)
  have h_mapDomain_of_notMem_range (l : β) (h : l ∉ Set.range f) : (mapDomain f x) l = (mapDomain f y) l := by
    simp [mapDomain_of_notMem_range _ _ h]
  have h_exists_mapDomain (i : α) (hi : ∀ j < i, x j = y j) (hlt : x i < y i) :
      ∃ i, (∀ j < i, (mapDomain f x) j = (mapDomain f y) j) ∧ (mapDomain f x) i < (mapDomain f y) i := by
    refine ⟨f i, fun l hl => ?_, by simpa [hf.injective] using hlt⟩
    by_cases h : l ∈ Set.range f
    · exact h_mapDomain_apply i hi l hl h
    · exact h_mapDomain_of_notMem_range l h
  have h_mpr :
      (∃ i, (∀ j < i, x j = y j) ∧ x i < y i) →
        ∃ i, (∀ j < i, (mapDomain f x) j = (mapDomain f y) j) ∧ (mapDomain f x) i < (mapDomain f y) i := by
    rintro ⟨i, hi, hlt⟩
    exact h_exists_mapDomain i hi hlt
  show toLex (mapDomain f x) < toLex (mapDomain f y) ↔ toLex x < toLex y
  simp only [Lex.lt_iff, ofLex_toLex]
  constructor
  · exact h_mp
  · exact h_mpr

open _root_.Finsupp in
/-- A strictly monotone change of the index keeps the lexicographic order.
(Tau Ceti: `Finsupp.toLex_mapDomain_le_toLex_mapDomain_iff`) -/
theorem Finsupp.toLex_mapDomain_le_toLex_mapDomain_iff {α β M : Type*} [LinearOrder α] [LinearOrder β]
    [AddCommMonoid M] [PartialOrder M] {f : α → β} (hf : StrictMono f) {x y : α →₀ M} :
    toLex (mapDomain f x) ≤ toLex (mapDomain f y) ↔ toLex x ≤ toLex y := by
  simp only [le_iff_lt_or_eq, toLex_mapDomain_lt_toLex_mapDomain_iff hf, toLex_inj,
    (mapDomain_injective hf.injective).eq_iff]

end Paclib
