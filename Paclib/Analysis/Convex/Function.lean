/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Analysis.Convex.Function`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

open _root_.Filter in
/-- Let `f` be convex on `S`, and let `x ∈ S`. If the ray from `x` through `y` has points arbitrarily far out that lie in `S` and at
which `f` is at most `M`, then `f y ≤ f x`.
(abc-lean: `ConvexOn.le_of_eventually_le_on_ray`, there over `ℝ` and for all points far out) -/
theorem ConvexOn.le_of_frequently_le_on_ray {f : E → 𝕜} {S : Set E} (hf : ConvexOn 𝕜 S f) {x y : E} (hx : x ∈ S) {M : 𝕜}
    (far : ∃ᶠ t : 𝕜 in atTop, x + t • (y - x) ∈ S ∧ f (x + t • (y - x)) ≤ M) :
    f y ≤ f x := by
  have h_eq (t : 𝕜) (ht : 1 < t) : (1 - t⁻¹) • x + t⁻¹ • (x + t • (y - x)) = y := by
    simp [(one_pos.trans ht).ne', sub_smul, ← add_assoc]
  have h_le (t : 𝕜) (ht : 1 < t) (mem : x + t • (y - x) ∈ S) : f y ≤ (1 - t⁻¹) * f x + t⁻¹ * f (x + t • (y - x)) :=
    (congrArg f (h_eq t ht)).symm.trans_le (hf.2 hx mem (sub_nonneg.2 (inv_le_one_of_one_le₀ ht.le))
      (inv_nonneg.2 (one_pos.trans ht).le) (sub_add_cancel ..))
  have h_le_inv_mul (t : 𝕜) (ht : 1 < t) (mem : x + t • (y - x) ∈ S) (le : f (x + t • (y - x)) ≤ M) :
      f y - f x ≤ t⁻¹ * (M - f x) := by
    linarith [h_le t ht mem, mul_le_mul_of_nonneg_left le (inv_nonneg.2 (one_pos.trans ht).le)]
  have h_mul_le (t : 𝕜) (ht : 1 < t) (mem : x + t • (y - x) ∈ S) (le : f (x + t • (y - x)) ≤ M) :
      t * (f y - f x) ≤ M - f x :=
    (le_inv_mul_iff₀ (one_pos.trans ht)).1 (h_le_inv_mul t ht mem le)
  show f y ≤ f x
  by_contra! h
  obtain ⟨t, ⟨mem, le⟩, ht, hMt⟩ := (far.and_eventually ((eventually_gt_atTop 1).and
    (eventually_gt_atTop ((M - f x) / (f y - f x))))).exists
  exact ((div_lt_iff₀ (sub_pos.2 h)).1 hMt).not_ge (h_mul_le t ht mem le)

open _root_.Filter in
/-- A convex function on a vector space that is bounded above is constant. (abc-lean:
`ConvexOn.eq_of_forall_le`, there over `ℝ`) -/
theorem ConvexOn.eq_of_forall_le {f : E → 𝕜} (hf : ConvexOn 𝕜 Set.univ f) {M : 𝕜} (le : ∀ x, f x ≤ M) (x y : E) :
    f x = f y :=
  have all (x y) : f y ≤ f x := Paclib.ConvexOn.le_of_frequently_le_on_ray hf trivial (M := M) (by simp [le, atTop_neBot])
  (all y x).antisymm (all x y)

open _root_.Filter in
/-- A convex function on `(-∞, a]` is monotone if it is at most `C` at points arbitrarily near `-∞`. (abc-lean:
`ConvexOn.monotoneOn_of_eventually_le`, there over `ℝ` and for all points near `-∞`) -/
theorem ConvexOn.monotoneOn_of_frequently_le {m : 𝕜 → 𝕜} {a C : 𝕜} (hm : ConvexOn 𝕜 (Set.Iic a) m)
    (le : ∃ᶠ x in atBot, m x ≤ C) :
    MonotoneOn m (Set.Iic a) := by
  have h_tendsto (y x : 𝕜) (lt : y < x) : Tendsto (fun s : 𝕜 => (-x + s) * (y - x)⁻¹) atBot atTop :=
    (tendsto_atBot_add_const_left _ (-x) tendsto_id).atBot_mul_const_of_neg (inv_lt_zero.2 (sub_neg.2 lt))
  have h_eq (y x : 𝕜) (lt : y < x) (s : 𝕜) : x + ((-x + s) * (y - x)⁻¹) • (y - x) = s := by
    rw [smul_eq_mul, inv_mul_cancel_right₀ (sub_neg.2 lt).ne, add_neg_cancel_left]
  have h_frequently (y x : 𝕜) (lt : y < x) : ∃ᶠ t : 𝕜 in atTop, x + t • (y - x) ∈ Set.Iic a ∧ m (x + t • (y - x)) ≤ C :=
    (h_tendsto y x lt).frequently
      ((le.and_eventually (eventually_le_atBot a)).mono fun s hs => (h_eq y x lt s).symm ▸ hs.symm)
  show MonotoneOn m (Set.Iic a)
  exact monotoneOn_iff_forall_lt.2 fun y _ x hx lt => Paclib.ConvexOn.le_of_frequently_le_on_ray hm hx (h_frequently y x lt)

/-- If a convex function `f` on a vector space has `f (t v) ≤ t c` for all scalars `t`, then `f
(x + v) = f x + c` for every `x`. (abc-lean: `ConvexOn.apply_add_eq_of_le_on_line`, there over `ℝ`) -/
theorem ConvexOn.apply_add_eq_of_le_on_line {f : E → 𝕜} (hf : ConvexOn 𝕜 Set.univ f) {v : E} {c : 𝕜}
    (line : ∀ t : 𝕜, f (t • v) ≤ t * c) (x : E) :
    f (x + v) = f x + c := by
  have convex : ConvexOn 𝕜 .univ fun t : 𝕜 => f (x + t • v) - t * c :=
    ((hf.translate_right x).comp_linearMap (.toSpanSingleton 𝕜 E v)).sub
      ((LinearMap.toSpanSingleton 𝕜 𝕜 c).concaveOn convex_univ)
  have midpoint (t : 𝕜) : f (x + t • v) ≤ 2⁻¹ * f ((2 : 𝕜) • x) + 2⁻¹ * f ((2 * t) • v) := by
    simpa [smul_smul] using hf.2 (Set.mem_univ ((2 : 𝕜) • x)) (Set.mem_univ ((2 * t) • v))
      one_half_pos.le one_half_pos.le (add_halves 1)
  have bounded (t : 𝕜) : f (x + t • v) - t * c ≤ f ((2 : 𝕜) • x) / 2 := by
    linarith [midpoint t, line (2 * t)]
  show f (x + v) = f x + c
  simpa [sub_eq_iff_eq_add] using Paclib.ConvexOn.eq_of_forall_le convex bounded 1 0

end Paclib
