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
  simp only [Lex.lt_iff, ofLex_toLex]
  constructor
  · rintro ⟨k, hk, hlt⟩
    obtain ⟨i, rfl⟩ : k ∈ Set.range f := by
      by_contra h
      simp [mapDomain_of_notMem_range _ _ h] at hlt
    refine ⟨i, fun j hj => ?_, by simpa [hf.injective] using hlt⟩
    simpa [hf.injective] using hk (f j) (hf hj)
  · rintro ⟨i, hi, hlt⟩
    refine ⟨f i, fun l hl => ?_, by simpa [hf.injective] using hlt⟩
    by_cases h : l ∈ Set.range f
    · obtain ⟨j, rfl⟩ := h
      simpa [hf.injective] using hi j (hf.lt_iff_lt.1 hl)
    · simp [mapDomain_of_notMem_range _ _ h]

open _root_.Finsupp in
/-- A strictly monotone change of the index keeps the lexicographic order.
(Tau Ceti: `Finsupp.toLex_mapDomain_le_toLex_mapDomain_iff`) -/
theorem Finsupp.toLex_mapDomain_le_toLex_mapDomain_iff {α β M : Type*} [LinearOrder α] [LinearOrder β]
    [AddCommMonoid M] [PartialOrder M] {f : α → β} (hf : StrictMono f) {x y : α →₀ M} :
    toLex (mapDomain f x) ≤ toLex (mapDomain f y) ↔ toLex x ≤ toLex y := by
  simp only [le_iff_lt_or_eq, toLex_mapDomain_lt_toLex_mapDomain_iff hf, toLex_inj,
    (mapDomain_injective hf.injective).eq_iff]

end Paclib
