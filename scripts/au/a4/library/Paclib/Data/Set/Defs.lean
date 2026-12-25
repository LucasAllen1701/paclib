import Mathlib.Tactic

/-! Staged by the antiunifier (A4, scripts/au/a4/cross.py): shared lemmas whose statements mention only Mathlib and Lean. Not part of paclib until reviewed. -/

namespace Paclib

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem mem_mk_sub_of_sub_lt_of_testBit_eq_true_iff_mem_mk_sub_of_testBit_eq_true : ∀ {X : Type u_1} {k k' : ℕ} (E' : Fin k' → Set X) ⦃i : Fin (OfNat.ofNat 2 ^ (k + k'))⦄ (x : X) (bit : ℕ) (hbit_k' : bit - k < k'), (i.val.testBit bit = true ↔ x ∈ E' ⟨bit - k, hbit_k'⟩) → i.val.testBit bit = true → x ∈ E' ⟨bit - k, hbit_k'⟩ := by
  intro X k k' E' j
  intro x bit hbit_k' hj_iff h_j
  exact hj_iff.mp h_j

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem notMem_mk_sub_of_sub_lt_of_testBit_eq_true_iff_mem_mk_sub_of_testBit_eq_false : ∀ {X : Type u_1} {k k' : ℕ} (E' : Fin k' → Set X) ⦃j : Fin (OfNat.ofNat 2 ^ (k + k'))⦄ (x : X) (bit : ℕ) (hbit_k' : bit - k < k'), (j.val.testBit bit = true ↔ x ∈ E' ⟨bit - k, hbit_k'⟩) → j.val.testBit bit = false → x ∉ E' ⟨bit - k, hbit_k'⟩ := by
  intro X k k' E' i
  intro x bit hbit_k' hi_iff h_i
  exact fun h => by simp [hi_iff.mpr h] at h_i

end Paclib
