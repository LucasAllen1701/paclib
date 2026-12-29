/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Matrix _root_.Polynomial in
/-- A nilpotent `n × n` matrix has characteristic polynomial `X ^ n`: the difference is a
nilpotent polynomial. (abc-lean: `Matrix.charpoly_eq_X_pow_of_isNilpotent`) -/
theorem Matrix.charpoly_eq_X_pow_of_isNilpotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] [NoZeroDivisors R] {M : Matrix ι ι R} (hM : IsNilpotent M) :
    M.charpoly = X ^ Fintype.card ι :=
  sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent hM).eq_zero

open _root_.Matrix _root_.Polynomial in
/-- A unipotent matrix has determinant one. (abc-lean: `Matrix.det_one_add_of_isNilpotent`) -/
theorem Matrix.det_one_add_of_isNilpotent {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
    [CommRing R] [NoZeroDivisors R] {M : Matrix ι ι R} (hM : IsNilpotent M) :
    (1 + M).det = 1 := by
  simpa [eval_charpoly] using congr(eval 1 $(charpoly_eq_X_pow_of_isNilpotent hM.neg))

open _root_.Matrix _root_.Polynomial in
/-- A nilpotent `n × n` matrix `M` satisfies `M ^ k = 0` for all `k ≥ n`. (abc-lean:
`Matrix.pow_eq_zero_of_isNilpotent_of_card_le`) -/
theorem Matrix.pow_eq_zero_of_isNilpotent_of_card_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] [NoZeroDivisors R] {M : Matrix ι ι R} (hM : IsNilpotent M) {k : ℕ}
    (le : Fintype.card ι ≤ k) :
    M ^ k = 0 :=
  pow_eq_zero_of_le le (by simpa [charpoly_eq_X_pow_of_isNilpotent hM] using M.aeval_self_charpoly)

open _root_.Matrix _root_.Module in
/-- A matrix that lowers a finite chain of submodules from `0` to the whole space by one step is
nilpotent. (abc-lean: `Matrix.isNilpotent_of_mulVec_mem`) -/
theorem Matrix.isNilpotent_of_mulVec_mem {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι R} {F : ℕ → Submodule R (ι → R)} {N : ℕ} (bot : F 0 = ⊥) (top : F N = ⊤)
    (lowers : ∀ k : ℕ, ∀ v ∈ F (k + 1), M *ᵥ v ∈ F k) :
    IsNilpotent M := by
  have h_zero : ∀ v ∈ F 0, M ^ 0 *ᵥ v = 0 := by
    simp [bot]
  have h_mulVec_pow_add_one (k : ℕ) (ih : ∀ v ∈ F k, M ^ k *ᵥ v = 0) : ∀ v ∈ F (k + 1), M ^ (k + 1) *ᵥ v = 0 :=
    fun v hv => by rw [pow_succ, ← mulVec_mulVec, ih _ (lowers k v hv)]
  have kills (k : ℕ) : ∀ v ∈ F k, M ^ k *ᵥ v = 0 := by
    induction k with
    | zero => exact h_zero
    | succ k ih => exact h_mulVec_pow_add_one k ih
  show IsNilpotent M
  exact ⟨N, ext_iff_mulVec.2 fun v => by simpa [top] using kills N v⟩

end Paclib
