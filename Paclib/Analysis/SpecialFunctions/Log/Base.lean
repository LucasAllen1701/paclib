/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Paclib.Algebra.Ring.Nat
import Paclib.Analysis.Complex.ExponentialBounds
import Paclib.Data.Nat.Size
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Analysis.SpecialFunctions.Log.Base`.

## From the VP ≠ VNP and ETH projects

The lemmas marked "A5" generalize statements that repeat in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0. `docs/A5-library.md` says how they were chosen.
-/

namespace Paclib

open _root_.Real Filter

/-- (crypto-notes: `Real.logb_one_div`) -/
theorem Real.logb_one_div (b x : ℝ) : logb b (1 / x) = -logb b x := by simp

/-- (crypto-notes: `Real.logb_mul_log`) -/
theorem Real.logb_mul_log {b x : ℝ} (hb : 1 < b) : logb b x * log b = log x := div_mul_cancel₀ _ (log_pos hb).ne'

/-- (crypto-notes: `Real.logb_two_le_logb_two`) -/
theorem Real.logb_two_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : logb 2 x ≤ logb 2 y := logb_le_logb_of_le one_lt_two hx h

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Real.logb_self_pow {b : ℝ} (hb : 1 < b) (n : ℕ) : Real.logb b (b ^ n) = n := by
  rw [Real.logb_pow, Real.logb_self_eq_one hb, mul_one]

/-- (A5: 6 statements, found 22 times in Anthropic ETH) -/
theorem Real.natCast_le_logb {b x : ℝ} (hb : 1 < b) {n : ℕ} (h : b ^ n ≤ x) : (n : ℝ) ≤ Real.logb b x :=
  (Real.logb_self_pow hb n).symm.trans_le (Real.logb_le_logb_of_le hb (pow_pos (zero_lt_one.trans hb) n) h)

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Real.natCast_le_logb_two_natCast_mul_natCast {K k m e : ℕ} (hK : 2 ≤ K) (hk : 0 < k) (h : K ^ e ≤ m) :
    (e : ℝ) ≤ Real.logb 2 (k * m) := by
  have h_two_pow_le : 2 ^ e ≤ k * m := ((Nat.pow_le_pow_left hK e).trans h).trans (Nat.le_mul_of_pos_left m hk)
  show (e : ℝ) ≤ Real.logb 2 (k * m)
  exact Real.natCast_le_logb one_lt_two (by exact_mod_cast h_two_pow_le)

/-- (A5: found 4 times in Anthropic ETH) -/
theorem Real.logb_two_two_mul_natCast_le (n : ℕ) : Real.logb 2 (2 * n) ≤ n := by
  have h_two_mul_natCast_le : (2 : ℝ) * n ≤ 2 ^ n := by exact_mod_cast Nat.two_mul_le_two_pow n
  have h_logb_two_two_mul_zero_le : Real.logb 2 (2 * (0 : ℕ)) ≤ (0 : ℕ) := by
    simp
  have h_of_pos (hn : 0 < n) : Real.logb 2 (2 * n) ≤ n :=
    (Real.logb_le_logb_of_le one_lt_two (by positivity) h_two_mul_natCast_le).trans_eq (Real.logb_self_pow one_lt_two n)
  show Real.logb 2 (2 * n) ≤ n
  rcases n.eq_zero_or_pos with rfl | hn
  · exact h_logb_two_two_mul_zero_le
  · exact h_of_pos hn

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem Real.tendsto_logb_natCast_atTop_atTop {b : ℝ} (hb : 1 < b) :
    Filter.Tendsto (fun n : ℕ => Real.logb b n) Filter.atTop Filter.atTop :=
  (Real.tendsto_logb_atTop hb).comp tendsto_natCast_atTop_atTop

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Real.logb_two_natCast_add_two_pow_le {m : ℕ} (hm : 0 < m) (k : ℕ) :
    Real.logb 2 (m + 2) ^ k ≤ ((3 * k.factorial * 2 ^ k : ℕ) : ℝ) * m := by
  have h_one_le_natCast : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h_log_natCast_add_two_nonneg : 0 ≤ Real.log (m + 2) := Real.log_nonneg (by linarith)
  have h_logb_two_natCast_add_two_le : Real.logb 2 (m + 2) ≤ 2 * Real.log (m + 2) :=
    (div_le_iff₀ (Real.log_pos one_lt_two)).2 (by nlinarith [Real.one_div_two_lt_log_two])
  have h_log_natCast_add_two_pow_le : Real.log (m + 2) ^ k ≤ k.factorial * (m + 2) :=
    ((div_le_iff₀' (Nat.cast_pos.2 k.factorial_pos)).1 (Real.pow_div_factorial_le_exp _ h_log_natCast_add_two_nonneg k)).trans_eq
      (by rw [Real.exp_log (by positivity)])
  have h4 : (k.factorial : ℝ) * (m + 2) ≤ k.factorial * (3 * m) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  show Real.logb 2 (m + 2) ^ k ≤ ((3 * k.factorial * 2 ^ k : ℕ) : ℝ) * m
  calc Real.logb 2 (m + 2) ^ k ≤ (2 * Real.log (m + 2)) ^ k :=
    pow_le_pow_left₀ (Real.logb_nonneg one_lt_two (by linarith)) h_logb_two_natCast_add_two_le k
    _ = 2 ^ k * Real.log (m + 2) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (k.factorial * (3 * m)) := mul_le_mul_of_nonneg_left (h_log_natCast_add_two_pow_le.trans h4) (by positivity)
    _ = ((3 * k.factorial * 2 ^ k : ℕ) : ℝ) * m := by push_cast; ring

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Real.natCast_clog_two_ceil_lt {x : ℝ} (hx : 1 ≤ x) : (Nat.clog 2 ⌈x⌉₊ : ℝ) < Real.logb 2 x + 1 := by
  have h_logb_two_nonneg : 0 ≤ Real.logb 2 x := Real.logb_nonneg one_lt_two hx
  have h2 : 0 < Nat.clog 2 ⌈x⌉₊ → ((2 ^ (Nat.clog 2 ⌈x⌉₊ - 1) : ℕ) : ℝ) < x := fun h =>
    Nat.lt_ceil.1 ((Nat.lt_clog_iff_pow_lt one_lt_two).1 (Nat.sub_one_lt h.ne'))
  have h3 : 0 < Nat.clog 2 ⌈x⌉₊ → ((Nat.clog 2 ⌈x⌉₊ - 1 : ℕ) : ℝ) < Real.logb 2 x := fun h =>
    (Real.logb_self_pow one_lt_two _).symm.trans_lt (Real.logb_lt_logb one_lt_two (by positivity) (by exact_mod_cast h2 h))
  have h_natCast_clog_lt_of_eq_zero (h : Nat.clog 2 ⌈x⌉₊ = 0) : (Nat.clog 2 ⌈x⌉₊ : ℝ) < Real.logb 2 x + 1 := by
    rw [h]
    exact_mod_cast h_logb_two_nonneg.trans_lt (lt_add_one _)
  have h_of_clog_two_ceil_pos (h : 0 < Nat.clog 2 ⌈x⌉₊) : (Nat.clog 2 ⌈x⌉₊ : ℝ) < Real.logb 2 x + 1 :=
    sub_lt_iff_lt_add.1 ((Nat.cast_pred h).symm.trans_lt (h3 h))
  show (Nat.clog 2 ⌈x⌉₊ : ℝ) < Real.logb 2 x + 1
  rcases Nat.eq_zero_or_pos (Nat.clog 2 ⌈x⌉₊) with h | h
  · exact h_natCast_clog_lt_of_eq_zero h
  · exact h_of_clog_two_ceil_pos h

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Real.natCast_size_le_two_mul_logb_two_natCast {n : ℕ} (hn : 2 ≤ n) : (n.size : ℝ) ≤ 2 * Real.logb 2 n := by
  have h_two_pow_size_le : 2 ^ n.size ≤ n ^ 2 := (Nat.two_pow_size_le_two_mul (by omega)).trans (by nlinarith)
  show (n.size : ℝ) ≤ 2 * Real.logb 2 n
  exact (Real.natCast_le_logb one_lt_two (by exact_mod_cast h_two_pow_size_le)).trans_eq (Real.logb_pow 2 (n : ℝ) 2)

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Real.natCast_size_pow_le {b : ℕ} (hb : 0 < b) (d : ℕ) : ((b ^ d).size : ℝ) ≤ d * Real.logb 2 b + 1 := by
  have h_two_pow_size_pow_le : 2 ^ (b ^ d).size ≤ 2 * b ^ d := Nat.two_pow_size_le_two_mul (Nat.pow_pos hb).ne'
  have h_logb_two_two_mul_natCast_pow : Real.logb 2 (2 * (b : ℝ) ^ d) = d * Real.logb 2 b + 1 := by
    rw [Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two, Real.logb_pow, add_comm]
  show ((b ^ d).size : ℝ) ≤ d * Real.logb 2 b + 1
  exact (Real.natCast_le_logb one_lt_two (by exact_mod_cast h_two_pow_size_pow_le)).trans_eq h_logb_two_two_mul_natCast_pow

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Real.logb_two_rpow_div_le {p q t n : ℕ} (hq : 0 < q) (h : p * (n.log2.log2 + 2) ≤ q * t) :
    Real.logb 2 (n + 2) ^ ((p : ℝ) / q) ≤ 2 ^ t := by
  have h_add_two_le : ∀ m : ℕ, m + 2 ≤ 2 ^ (m.log2 + 2) := fun m =>
    (Nat.add_le_add (Nat.lt_log2_self (n := m)) (Nat.one_le_two_pow (n :=
      m.log2 + 1))).trans_eq (by rw [pow_succ 2 (m.log2 + 1), mul_two])
  have h_logb_two_natCast_add_two_le : Real.logb 2 (n + 2) ≤ n.log2 + 2 :=
      (Real.logb_le_iff_le_rpow one_lt_two (by positivity)).2 (by exact_mod_cast h_add_two_le n)
  have h_le_two_pow_log2_log2_add_two : Real.logb 2 (n + 2) ≤ 2 ^ (n.log2.log2 + 2) := h_logb_two_natCast_add_two_le.trans (by exact_mod_cast h_add_two_le n.log2)
  have h3 : ((n.log2.log2 + 2 : ℕ) : ℝ) * (p / q) ≤ t := by
    rw [mul_div_assoc', div_le_iff₀' (Nat.cast_pos.2 hq)]; exact_mod_cast (mul_comm _ _).trans_le h
  have h4 : 0 ≤ Real.logb 2 (n + 2) := Real.logb_nonneg one_lt_two (le_add_of_nonneg_of_le n.cast_nonneg one_le_two)
  have h5 : ((2 : ℝ) ^ (n.log2.log2 + 2)) ^ ((p : ℝ) / q) = 2 ^ (((n.log2.log2 + 2 : ℕ) : ℝ) * (p / q)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  have h6 : (2 : ℝ) ^ (((n.log2.log2 + 2 : ℕ) : ℝ) * (p / q)) ≤ 2 ^ t :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two h3).trans_eq (Real.rpow_natCast 2 t)
  show Real.logb 2 (n + 2) ^ ((p : ℝ) / q) ≤ 2 ^ t
  exact (Real.rpow_le_rpow h4 h_le_two_pow_log2_log2_add_two (by positivity)).trans (h5.trans_le h6)

end Paclib
