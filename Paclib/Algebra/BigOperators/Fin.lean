/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.BigOperators.Fin`.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem List.length_flatten_ofFn {α : Type*} {n c : ℕ} {f : Fin n → List α} {i : Fin n} (hi : f i = [])
    (h : ∀ j, j ≠ i → (f j).length = c) : (List.ofFn f).flatten.length = (n - 1) * c := by
  have h_length_flatten_ofFn : (List.ofFn f).flatten.length = ∑ j, (f j).length :=
      by rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]; rfl
  have h_sum_erase_univ_length : ∑ j ∈ Finset.univ.erase i, (f j).length = (n - 1) * c := by
    rw [Finset.sum_congr rfl fun j hj =>
      h j (Finset.ne_of_mem_erase hj), Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h_sum_erase_univ : ∑ j ∈ Finset.univ.erase i, (f j).length = ∑ j, (f j).length := Finset.sum_erase _ (by rw [hi]; rfl)
  show (List.ofFn f).flatten.length = (n - 1) * c
  exact h_length_flatten_ofFn.trans (h_sum_erase_univ.symm.trans h_sum_erase_univ_length)

open _root_.Fin in
/-- The last partial product is the product of all entries.
(Tau Ceti: `Fin.partialProd_last`) -/
@[to_additive /-- The last partial sum is the sum of all entries. -/]
theorem Fin.partialProd_last {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) :
    partialProd f (last n) = ∏ i, f i := by
  rw [partialProd, val_last]
  rw [(List.take_eq_self_iff _).mpr (by simp), prod_ofFn]

open _root_.Fin in
/-- Multiplying two neighbouring entries together does not change the product.
(Tau Ceti: `Fin.prod_contractNth_castSucc`) -/
@[to_additive /-- Adding two neighbouring entries together does not change the sum. -/]
theorem Fin.prod_contractNth_castSucc {M : Type*} [CommMonoid M] {n : ℕ} (j : Fin (n + 1))
    (g : Fin (n + 2) → M) : ∏ k, contractNth j.castSucc (· * ·) g k = ∏ k, g k := by
  have hlast : j.castSucc.succ.succAbove (last (n + 1)) = last (n + 2) :=
    succAbove_of_le_castSucc _ _ (by simp [le_def]; omega)
  rw [← partialProd_last, ← partialProd_last, partialProd_contractNth, Function.comp_apply,
    hlast]

open _root_.Fin in
/-- Multiplying two neighbouring entries together does not change the last partial product, in any monoid.
(Tau Ceti: `Fin.partialProd_contractNth_castSucc`) -/
@[to_additive /-- Adding two neighbouring entries together does not change the last partial sum, in any additive monoid. -/]
theorem Fin.partialProd_contractNth_castSucc {M : Type*} [Monoid M] {n : ℕ} (j : Fin n)
    (y : Fin (n + 1) → M) :
    partialProd (contractNth j.castSucc (· * ·) y) (last n) = partialProd y (last (n + 1)) := by
  rw [partialProd_contractNth, Function.comp_apply, succAbove_of_le_castSucc, succ_last]
  simp [le_def]

open _root_.Fin in
/-- If `f` is `1` beyond `i`, its product is the product of the entries before `i`, times `f i`.
(Tau Ceti: `Fin.prod_univ_eq_prod_castLE_mul`) -/
@[to_additive /-- If `f` is `0` beyond `i`, its sum is the sum of the entries before `i`, plus `f i`. -/]
theorem Fin.prod_univ_eq_prod_castLE_mul {M : Type*} [CommMonoid M] {n : ℕ} (i : Fin n)
    (f : Fin n → M) (hf : ∀ j, i < j → f j = 1) :
    ∏ j, f j = (∏ j : Fin i, f (castLE i.is_lt.le j)) * f i := by
  have hIio : Finset.univ.map (castLEEmb i.is_lt.le) = Finset.Iio i := by
    simp [← Finset.coe_inj, Set.Iio_def]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.Iic i))
      fun j _ hj => hf j (by simpa using hj),
    ← Finset.insert_Iio, Finset.prod_insert Finset.notMem_Iio_self, mul_comm, ← hIio,
    Finset.prod_map]
  simp only [castLEEmb_apply]

/-- `finSigmaFinEquiv` lists the blocks one after another: it carries the lexicographic order to the order of `Fin`.
(Tau Ceti: `finSigmaFinEquiv_lt_finSigmaFinEquiv_iff`) -/
theorem finSigmaFinEquiv_lt_finSigmaFinEquiv_iff {k : ℕ} {d : Fin k → ℕ}
    {x y : (i : Fin k) × Fin (d i)} :
    finSigmaFinEquiv x < finSigmaFinEquiv y ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ (x.2 : ℕ) < y.2 := by
  set s : Fin k → ℕ := fun i => ∑ j : Fin i, d (Fin.castLE i.2.le j) with hs
  have hoff (i j : Fin k) (h : i < j) : s i + d i ≤ s j := by
    set F : ℕ → ℕ := fun l => if h : l < k then d ⟨l, h⟩ else 0
    have hF (i : Fin k) : s i = ∑ l ∈ Finset.range i, F l := by
      rw [hs, ← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_congr _ _ fun l => ?_
      simp [F, l.2.trans i.2, Fin.castLE]
    have hFi : F i = d i := by simp [F]
    rw [hF, hF, ← hFi, ← Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico F (Fin.lt_def.1 h)]
    exact Nat.le_add_right _ _
  have hval (x : (i : Fin k) × Fin (d i)) : (finSigmaFinEquiv x : ℕ) = s x.1 + x.2 :=
    finSigmaFinEquiv_apply x
  rw [Fin.lt_def, hval, hval]
  rcases x with ⟨i, a⟩
  rcases y with ⟨j, c⟩
  dsimp only
  rcases lt_trichotomy i j with h | rfl | h
  · have := hoff i j h
    simp only [h, true_or, iff_true]
    omega
  · simp
  · have := hoff j i h
    simp only [h.not_gt, h.ne', false_and, or_self, iff_false, not_lt]
    omega

/-- A product over `Fin 3`, starting from any index.
(Tau Ceti: `sum_fin_three_rotate`) -/
@[to_additive /-- A sum over `Fin 3`, starting from any index. -/]
theorem Fin.prod_univ_three_rotate {M : Type*} [CommMonoid M] (f : Fin 3 → M) (j : Fin 3) :
    ∏ m, f m = f j * f (j + 1) * f (j + 2) := by
  have h : ∏ m : Fin 3, f (j + m) = ∏ m : Fin 3, f m :=
    Fintype.prod_equiv (Equiv.addLeft j) _ _ fun _ => rfl
  rw [← h, Fin.prod_univ_three, add_zero]

end Paclib
