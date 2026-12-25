/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Tactic

/-!
# Shared lemmas found by the antiunifier

The antiunifier (A4, `docs/A4.md`) found each of these lemmas in more than one file of Tao's
measure theory companion, chapters 1.1 to 1.3, in the *Analysis I* repository
(`scripts/au/a4/files.txt`). Their statements mention only Mathlib and Lean, so each sits at the
path of the Mathlib file it can first follow (SPEC §9.1).

Each is kept because `exact?` cannot prove it from Mathlib alone (the exact? rule, SPEC §9.1).
The ones it can prove are listed with their Mathlib proofs in `docs/exact-rule.md`.
-/

namespace Paclib

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem mem_mk_sub_of_sub_lt_of_testBit_eq_true_iff_mem_mk_sub_of_testBit_eq_true : ∀ {X : Type*} {k k' : ℕ} (E' : Fin k' → Set X) ⦃i : Fin (OfNat.ofNat 2 ^ (k + k'))⦄ (x : X) (bit : ℕ) (hbit_k' : bit - k < k'), (i.val.testBit bit = true ↔ x ∈ E' ⟨bit - k, hbit_k'⟩) → i.val.testBit bit = true → x ∈ E' ⟨bit - k, hbit_k'⟩ := by
  intro X k k' E' j
  intro x bit hbit_k' hj_iff h_j
  exact hj_iff.mp h_j

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem notMem_mk_sub_of_sub_lt_of_testBit_eq_true_iff_mem_mk_sub_of_testBit_eq_false : ∀ {X : Type*} {k k' : ℕ} (E' : Fin k' → Set X) ⦃j : Fin (OfNat.ofNat 2 ^ (k + k'))⦄ (x : X) (bit : ℕ) (hbit_k' : bit - k < k'), (j.val.testBit bit = true ↔ x ∈ E' ⟨bit - k, hbit_k'⟩) → j.val.testBit bit = false → x ∉ E' ⟨bit - k, hbit_k'⟩ := by
  intro X k k' E' i
  intro x bit hbit_k' hi_iff h_i
  exact fun h => by simp [hi_iff.mpr h] at h_i

end Paclib
