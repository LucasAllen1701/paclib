/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib
import Paclib.Algebra.BigOperators.Ring.Finset
import Paclib.Algebra.Field.Basic
import Paclib.Algebra.Group.Basic
import Paclib.Algebra.Group.Nat.Defs
import Paclib.Algebra.Order.BigOperators.Group.Finset
import Paclib.Algebra.Order.BigOperators.Group.List
import Paclib.Algebra.Order.Field.Basic
import Paclib.Algebra.Order.Floor.Semiring
import Paclib.Algebra.Order.Group.Unbundled.Basic
import Paclib.Algebra.Order.Ring.Defs
import Paclib.Analysis.SpecificLimits.Normed
import Paclib.Data.Bool.Basic
import Paclib.Data.EReal.Inv
import Paclib.Data.Fintype.BigOperators
import Paclib.Data.Fintype.Card
import Paclib.LinearAlgebra.Matrix.ConjTranspose
import Paclib.Order.Interval.Set.Defs
import Paclib.Topology.Order.Basic

/-!
# The statements that paclib had before 2026-12-28, from the general forms that replaced them

The generalizer found that these lemmas hold more generally (`docs/exact-rule.md`). Each old statement follows from its new
form, or from one theorem of Mathlib. In a few of them a hypothesis that followed from the others is gone.
-/

namespace Paclib

/-! ## From the antiunifier -/

/-- `sub_sub_div_two_pos` -/
example : ∀ {t : ℝ} (a b : ℝ), t < b - a → 0 < (b - a - t) / 2 := fun _ _ h => sub_div_pos h two_pos

/-- `div_two_pow_add_one_nonneg` -/
example : ∀ (ε' : ℝ), 0 < ε' → ∀ (n : ℕ), 0 ≤ ε' / 2 ^ (n + 1) := fun _ h _ => div_pow_nonneg h.le zero_le_two _

/-- `mem_Ico_zero_one` -/
example : ∀ ⦃y : ℝ⦄, y < 1 → y ∈ Set.Icc 0 1 → y ∈ Set.Ico 0 1 := fun _ h₁ h => Set.mem_Ico_of_mem_Icc_of_lt h h₁

/-- `two_pow_add_one_mul` -/
example : ∀ {x : ℝ} (k : ℕ), 2 ^ (k + 1) * x = 2 * (2 ^ k * x) := fun _ => pow_add_one_mul _ _ _

/-- `two_pow_mul_nonneg` -/
example : ∀ {y : ℝ}, y ∈ Set.Ico 0 1 → ∀ (n : ℕ), 0 ≤ 2 ^ n * y := fun h _ => pow_mul_nonneg zero_le_two h.1 _

/-- `neg_nonneg_of_neg` -/
example : ∀ c < (0 : ℝ), (0 : ℝ) ≤ -c := fun _ h => neg_nonneg_of_neg h

/-- `two_mul_floor_le_floor_two_mul`, whose hypothesis was `⌊y⌋₊ ≤ y` -/
example : ∀ {y : ℝ}, ↑⌊y⌋₊ ≤ y → 2 * ⌊y⌋₊ ≤ ⌊2 * y⌋₊ := fun h =>
  mod_cast Nat.mul_floor_le_floor_natCast_mul 2 (h.trans' (Nat.cast_nonneg _))

/-- `floor_two_mul_lt_two_mul_floor_add_two`, which had `0 ≤ y` in a weaker form and the next statement as a hypothesis -/
example : ∀ {y : ℝ}, 0 ≤ y → ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2 := fun h =>
  mod_cast Nat.floor_natCast_mul_lt_mul_floor_add two_ne_zero h

/-- `natCast_floor_two_mul_lt` -/
example : ∀ {y : ℝ}, 0 ≤ y → ↑⌊2 * y⌋₊ < (2 : ℝ) * ↑⌊y⌋₊ + 2 := fun h =>
  mod_cast Nat.floor_natCast_mul_lt_mul_floor_add two_ne_zero h

/-- `div_two_pow_add_one_pos` -/
example : ∀ (ε' : ℝ), 0 < ε' → ∀ (n : ℕ), 0 < ε'.toEReal / 2 ^ (n + 1) :=
  fun _ h _ => EReal.div_pow_pos (EReal.coe_pos.2 h) two_pos (EReal.coe_ne_top 2) _

/-- `testBit_eq_false` -/
example : ∀ {k k' : ℕ} ⦃j : Fin (2 ^ (k + k'))⦄ (bit : ℕ), k + k' ≤ bit → j.val.testBit bit = false :=
  fun _ h => Nat.testBit_eq_false (Fin.is_lt _) h

/-- `notMem_mk_sub_of_testBit_eq_false` -/
example : ∀ {X : Type*} {k k' : ℕ} (E' : Fin k' → Set X) ⦃j : Fin (2 ^ (k + k'))⦄ (x : X) (bit : ℕ) (hbit_k' : bit - k < k'),
    (j.val.testBit bit = true ↔ x ∈ E' ⟨bit - k, hbit_k'⟩) → j.val.testBit bit = false → x ∉ E' ⟨bit - k, hbit_k'⟩ :=
  fun _ _ _ _ _ => Bool.not_of_eq_true_iff_of_eq_false

/-- `exists_pos` -/
example : ∀ {y : ℕ → ENNReal} {y₀ : ENNReal}, Filter.Tendsto y Filter.atTop (nhds y₀) → 0 < y₀ → ∃ n, 0 < y n :=
  fun h h₀ => Filter.Tendsto.exists_lt h h₀

/-- `summable_const` -/
example (ε' : ℝ) : Summable fun n : ℕ => ε' / 2 ^ (n + 1) :=
  (summable_nat_add_iff 1 (f := fun n : ℕ => ε' / 2 ^ n)).2 (summable_div_pow ε' (by simp))

/-! ## From the crypto-notes library -/


/-- `two_le_natCast_card` -/
example (K : Type*) [Field K] [Fintype K] : (2 : ℝ) ≤ Fintype.card K := two_le_natCast_card ℝ K

/-- `one_div_natCast_le_one_div_natCast_right` -/
example {S T : ℕ} (hS : 0 < S) (h : S ≤ T) : (1 / T : ℝ) ≤ 1 / S := one_div_natCast_le_one_div_natCast_right hS h

/-- `Fintype.sum_univ_sq_sub` -/
example {V : Type*} [Fintype V] (x : V → ℝ) (m : ℝ) :
    ∑ v, (x v - m) ^ 2 = ∑ v, x v ^ 2 - 2 * (∑ v, x v) * m + Fintype.card V * m ^ 2 := Fintype.sum_univ_sq_sub x m

/-- `Real.sq_div_two_mul_div_four` -/
example (t c : ℝ) : t ^ 2 / (2 * (c / 4)) = 2 * t ^ 2 / c := sq_div_two_mul_div_four t c

/-- `Real.two_mul_sq_mul_div_mul` -/
example (n ε c : ℝ) : 2 * (n * ε) ^ 2 / (n * c) = 2 * n * ε ^ 2 / c := two_mul_sq_mul_div_mul n ε c

/-- `one_sub_sum_le_prod_one_sub` -/
example {ι : Type*} {f : ι → ℝ} (s : Finset ι) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := one_sub_sum_le_prod_one_sub s h0 h1

/-- `Matrix.conjTranspose_submatrix_mul_submatrix` -/
example {ι κ : Type*} [Fintype κ] (T : Matrix κ ι ℂ) (τ : κ ≃ κ) (σ : ι ≃ ι) :
    (T.submatrix τ σ).conjTranspose * T.submatrix τ σ = (T.conjTranspose * T).submatrix σ σ :=
  Matrix.conjTranspose_submatrix_mul_submatrix T τ σ

/-- `sum_sumElim` -/
example {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [AddCommMonoid R]
    (f : (ι ⊕ κ → Bool) → R) : ∑ z, f z = ∑ x, ∑ v, f (Sum.elim x v) := sum_sumElim f

/-- `Finsupp.sum_id`, now a case of one theorem of Mathlib -/
example {σ : Type*} [Fintype σ] (s : σ →₀ ℕ) : (s.sum fun _ e => e) = ∑ i, s i := s.sum_fintype (fun _ e => e) fun _ => rfl

end Paclib
