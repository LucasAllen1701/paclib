/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2025 Ching-Tsun Chou.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Nth`

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (CSLib: `infinite_strictMono`) -/
theorem Set.Infinite.exists_strictMono_range_eq {s : Set ℕ} (hs : s.Infinite) : ∃ f : ℕ → ℕ, StrictMono f ∧ Set.range f = s :=
  ⟨Nat.nth (· ∈ s), Nat.nth_strictMono hs, Nat.range_nth_of_infinite hs⟩

/-- (CSLib: `nth_succ_gap`) -/
theorem Nat.not_of_nth_lt_of_lt_nth {p : ℕ → Prop} (hp : {n | p n}.Infinite) {k n : ℕ} (h : Nat.nth p n < k)
    (h' : k < Nat.nth p (n + 1)) : ¬p k := by
  classical
  intro hk
  have h_lt_count : n < Nat.count p k := (Nat.nth_lt_nth hp).1 (h.trans_eq (Nat.nth_count hk).symm)
  have h_count_lt : Nat.count p k < n + 1 := (Nat.nth_lt_nth hp).1 ((Nat.nth_count hk).trans_lt h')
  show False
  omega

/-- (CSLib: `nth_of_strictMono`) -/
theorem StrictMono.nth_mem_range_eq {f : ℕ → ℕ} (hf : StrictMono f) (n : ℕ) : Nat.nth (· ∈ Set.range f) n = f n := by
  rw [← Nat.nth_comp_of_strictMono hf (fun _ h => h) (fun h => absurd h (Set.infinite_range_of_injective hf.injective))]
  simp

/-- (CSLib: `strictMono_range_gap`) -/
theorem StrictMono.notMem_range {α : Type*} [Preorder α] {f : ℕ → α} (hf : StrictMono f) {a : α} {n : ℕ} (h : f n < a)
    (h' : a < f (n + 1)) : a ∉ Set.range f := by
  rintro ⟨m, rfl⟩
  exact absurd (hf.lt_iff_lt.1 h') (Nat.not_lt.2 (hf.lt_iff_lt.1 h))

/-- (CSLib: `base_zero_strictMono`) -/
theorem StrictMono.sub_zero {f : ℕ → ℕ} (hf : StrictMono f) : StrictMono (f · - f 0) :=
  fun _ _ h => Nat.sub_lt_sub_right (hf.monotone (Nat.zero_le _)) (hf h)

/-- (formal-conjectures: `Nat.nth_divisors_zero`, there for the divisors of a number) -/
theorem IsLeast.nth_zero {p : ℕ → Prop} {n : ℕ} (h : IsLeast {k | p k} n) : Nat.nth p 0 = n :=
  Nat.nth_zero.trans h.csInf_eq

open _root_.Nat in
/-- If no number that satisfies `p` has exactly `k` before it, `Nat.nth p k` is `0`.
(Tau Ceti: `Nat.nth_eq_zero_of_forall_count_ne`) -/
theorem Nat.nth_eq_zero_of_forall_count_ne {p : ℕ → Prop} [DecidablePred p] {k : ℕ}
    (h : ∀ n, p n → count p n ≠ k) : nth p k = 0 := by
  by_contra h'
  exact h _ (nth_mem_of_ne_zero h') (count_nth fun hf => lt_card_toFinset_of_nth_ne_zero h' hf)

open _root_.Nat in
/-- What `Nat.nth p k = m` means, also when there is no such number.
(Tau Ceti: `Nat.nth_eq_iff`) -/
theorem Nat.nth_eq_iff {p : ℕ → Prop} [DecidablePred p] {k m : ℕ} :
    nth p k = m ↔ (p m ∧ count p m = k) ∨ (m = 0 ∧ ∀ n, ¬(p n ∧ count p n = k)) := by
  grind [nth_count, nth_eq_zero_of_forall_count_ne]

end Paclib
