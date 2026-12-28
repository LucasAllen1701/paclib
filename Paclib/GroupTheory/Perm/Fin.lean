/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.GroupTheory.Perm.Fin`.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 2 times in OpenAI VP ≠ VNP) -/
theorem Fin.finRotate_ne {n : ℕ} (hn : 1 < n) (j : Fin n) : finRotate n j ≠ j := by
  show finRotate n j ≠ j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Equiv.Perm.mem_support.1 (support_finRotate.symm ▸ Finset.mem_univ j)

/-- `Fin 2` has only two permutations.
(Tau Ceti: `Equiv.Perm.eq_one_or_swap_fin_two`) -/
theorem Equiv.Perm.eq_one_or_eq_swap (e : Equiv.Perm (Fin 2)) :
    e = 1 ∨ e = Equiv.swap 0 1 := by
  have h_map_one (h0 : e 0 = 0) : e 1 = 1 :=
    Fin.eq_one_of_ne_zero _ fun h1 => Fin.zero_ne_one (e.injective (h1.trans h0.symm)).symm
  have h_map_zero (h0 : e 0 ≠ 0) : e 0 = 1 := Fin.eq_one_of_ne_zero _ h0
  have h_map_one_of_ne (h0 : e 0 ≠ 0) : e 1 = 0 :=
    not_not.1 fun h1 => Fin.zero_ne_one (e.injective ((h_map_zero h0).trans (Fin.eq_one_of_ne_zero _ h1).symm))
  have h_of_eq_zero (h0 : e 0 = 0) : e = 1 ∨ e = Equiv.swap 0 1 :=
    Or.inl (Equiv.ext (Fin.forall_fin_two.2 ⟨h0, h_map_one h0⟩))
  have h_of_ne_zero (h0 : e 0 ≠ 0) : e = 1 ∨ e = Equiv.swap 0 1 :=
    Or.inr (Equiv.ext (Fin.forall_fin_two.2 ⟨by simpa using h_map_zero h0, by simpa using h_map_one_of_ne h0⟩))
  show e = 1 ∨ e = Equiv.swap 0 1
  by_cases h0 : e 0 = 0
  · exact h_of_eq_zero h0
  · exact h_of_ne_zero h0

end Paclib
