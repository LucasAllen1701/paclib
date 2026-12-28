/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Analysis.Normed.Ring.InfiniteSum`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.RCLike _root_.Finset _root_.MeasureTheory in
/-- A finite product of absolutely convergent real or complex series may be multiplied out: the
products of one term from each series are summable, and their sum is the product of the sums.
(abc-lean: `RCLike.hasSum_pi_prod`) -/
theorem RCLike.hasSum_pi_prod {𝕜 L κ : Type*} [RCLike 𝕜] [Fintype L] [Countable κ] {f : L → κ → 𝕜}
    {s : L → 𝕜} (hf : ∀ l, HasSum (f l) (s l)) :
    HasSum (fun n : L → κ => ∏ l, f l (n l)) (∏ l, s l) := by
  let _ : MeasurableSpace κ := ⊤
  have count : Measure.pi (fun _ : L => .count) = (.count : Measure (L → κ)) :=
    Measure.ext_of_singleton fun n => by simp
  have integrable (l) : Integrable (f l) .count := integrable_count_iff.2 (hf l).summable.norm
  have product : Integrable (fun n : L → κ => ∏ l, f l (n l)) .count :=
    count ▸ .fintype_prod integrable
  show HasSum (fun (n : L → κ) => ∏ l : L, f l (n l)) (∏ l : L, s l)
  rw [(integrable_count_iff.1 product).of_norm.hasSum_iff]
  simpa [count, integral_countable, product, integrable, (hf _).tsum_eq] using
    integral_fintype_prod_eq_prod f (μ := fun _ => .count)

open _root_.HasSum _root_.Real in
open scoped _root_.ENNReal in
open ENNReal (ofReal) in
/-- A real series of nonnegative terms has the same sum in `[0, ∞]`. (abc-lean:
`HasSum.tsum_ofReal_eq`) -/
theorem HasSum.tsum_ofReal_eq {σ : Type*} {f : σ → ℝ} {S : ℝ} (series : HasSum f S)
    (nonneg : ∀ n, 0 ≤ f n) :
    ∑' n, ofReal (f n) = ofReal S := by
  rw [← ENNReal.ofReal_tsum_of_nonneg nonneg series.summable, series.tsum_eq]

open _root_.MeasureTheory in
open scoped _root_.ENNReal in
/-- **Tonelli's theorem** for a product of measurable functions of one variable each, with values
in `[0, ∞]`: for a σ-finite measure, the integral of `∏ i, f i (x i)` is the product of the
integrals of the `f i`. (abc-lean: `MeasureTheory.lintegral_fin_prod`) -/
theorem MeasureTheory.lintegral_fin_prod {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] {n : ℕ} {f : Fin n → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂.pi (fun _ => μ) = ∏ i, ∫⁻ a, f i a ∂μ := by
  have h_zero (f : Fin 0 → α → ℝ≥0∞) : (∫⁻ (x : Fin 0 → α), ∏ i, f i (x i) ∂Measure.pi fun x => μ) = ∏ i, ∫⁻ (a : α), f i a ∂μ := by
    simp
  have h_succ (n : ℕ)
      (ih : ∀ {f : Fin n → α → ℝ≥0∞}, (∀ (i : Fin n), Measurable (f i)) →
        (∫⁻ (x : Fin n → α), ∏ i, f i (x i) ∂Measure.pi fun x => μ) = ∏ i, ∫⁻ (a : α), f i a ∂μ) (f : Fin (n + 1) → α → ℝ≥0∞)
      (hf : ∀ i, Measurable (f i)) :
      (∫⁻ (x : Fin (n + 1) → α), ∏ i, f i (x i) ∂Measure.pi fun x => μ) = ∏ i, ∫⁻ (a : α), f i a ∂μ := by
    rw [← (measurePreserving_piFinSuccAbove _ 0).symm.lintegral_comp (by fun_prop),
      Fin.prod_univ_succ, ← ih (hf ·.succ),
      ← lintegral_prod_mul (hf 0).aemeasurable (Measurable.aemeasurable (by fun_prop))]
    simp [Fin.prod_univ_succ]
  show (∫⁻ (x : Fin n → α), ∏ i, f i (x i) ∂Measure.pi fun x => μ) = ∏ i, ∫⁻ (a : α), f i a ∂μ
  induction n with
  | zero => exact h_zero f
  | succ n ih => exact h_succ n ih f hf

open _root_.MeasureTheory in
open scoped _root_.ENNReal in
/-- Tonelli's theorem for series with terms in `[0, ∞]`: the sum over all tuples `b` of `∏ l, g l
(b l)` is the product over `l` of the sums of the `g l`. (abc-lean: `ENNReal.tsum_pi_prod`) -/
theorem ENNReal.tsum_pi_prod {ι α : Type*} [Fintype ι] [Countable α] (g : ι → α → ℝ≥0∞) :
    ∑' b : ι → α, ∏ l, g l (b l) = ∏ l, ∑' a, g l a := by
  let e := (Fintype.equivFin ι).symm
  let _ : MeasurableSpace α := ⊤
  show ∑' (b : ι → α), ∏ l, g l (b l) = ∏ l, ∑' (a : α), g l a
  rw [← (e.arrowCongr (.refl α)).tsum_eq]
  simpa [lintegral_countable', ← e.prod_comp] using
    Paclib.MeasureTheory.lintegral_fin_prod .count (f := fun i => g (e i)) fun _ => .of_discrete

end Paclib
