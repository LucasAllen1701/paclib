/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Lemmas marked "crypto-notes" are adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd),
which is dual licensed, MIT or CC0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.Monotone.Defs
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Fintype.Card`.

## From the crypto-notes library

`docs/crypto-notes.md` says how the lemmas marked "crypto-notes" were chosen.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 2 times in OpenAI SAT) -/
theorem List.length_eq_card {α : Type*} [Fintype α] {l : List α} (h : ∀ a, a ∈ l) (hl : l.Nodup) :
    l.length = Fintype.card α := by
  classical
  rw [← List.toFinset_card_of_nodup hl, ← Finset.card_univ]
  congr 1
  ext; simp [h]

/-- (A5: found 3 times in Anthropic ETH, OpenAI VP ≠ VNP) -/
theorem Fintype.card_pos_of_elem {α : Type*} [Fintype α] (a : α) : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨a⟩

/-- (A5: 2 statements, found 10 times in Anthropic VP ≠ VNP) -/
theorem Fintype.natCast_card_pos {α R : Type*} [Fintype α] [Nonempty α] [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] :
    (0 : R) < Fintype.card α :=
  Nat.cast_pos.2 Fintype.card_pos

/-- (crypto-notes: `two_le_cast_card`) -/
theorem two_le_natCast_card (R α : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R] [Fintype α] [Nontrivial α] :
    (2 : R) ≤ Fintype.card α := by
  exact_mod_cast Nat.mono_cast (α := R) (Fintype.one_lt_card (α := α))

open _root_.Finset in
/-- (Tau Ceti: `card_filter_le_card_filter_of_le`) -/
theorem Finset.card_filter_le_card_filter_of_le {α ι : Type*} [Fintype α] [Preorder ι] {u w : α → ι} (huw : u ≤ w)
    {p : ι → Prop} [DecidablePred p] (hp : Antitone p) : #{l | p (w l)} ≤ #{l | p (u l)} :=
  card_le_card (monotone_filter_right _ fun l _ hl => hp (huw l) hl)

open _root_.Finset in
/-- (Tau Ceti: `card_filter_lt_lt_card_filter_lt`) -/
theorem Finset.card_filter_lt_lt_card_filter_lt {I : Type*} [Preorder I] [Fintype I] [DecidableRel ((· < ·) : I → I → Prop)] {i j : I} (h : i < j) :
    #{k | k < i} < #{k | k < j} := by
  have h_subset : ({k | k < i} : Finset I) ⊆ ({k | k < j} : Finset I) := fun k hk =>
    mem_filter.2 ⟨mem_univ k, (mem_filter.1 hk).2.trans h⟩
  have h_ssubset : ({k | k < i} : Finset I) ⊂ ({k | k < j} : Finset I) :=
    (ssubset_iff_of_subset h_subset).2 ⟨i, by simpa using h, by simp⟩
  show #{k | k < i} < #{k | k < j}
  exact card_lt_card h_ssubset

/-- (Tau Ceti: a step of `Matrix.exists_hasMarginals_abs_le`, there in `ℝ`) -/
theorem Fintype.one_le_cast_card (α : Type*) [Fintype α] [Nonempty α] (R : Type*) [AddMonoidWithOne R] [PartialOrder R] [AddLeftMono R] [ZeroLEOneClass R] :
    (1 : R) ≤ Fintype.card α := by
  simpa using Nat.mono_cast (α := R) (Fintype.card_pos (α := α))

end Paclib
