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

open _root_.ConvexOn _root_.Filter _root_.Topology in
/-- Let `f` be convex on `S` and bounded above far out on the ray from `x ∈ S` through `y`, which
lies in `S`. Then `f y ≤ f x`. (abc-lean: `ConvexOn.le_of_eventually_le_on_ray`) -/
theorem ConvexOn.le_of_eventually_le_on_ray {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    {S : Set E} (hf : ConvexOn ℝ S f) {x y : E} (hx : x ∈ S) {M : ℝ}
    (far : ∀ᶠ t : ℝ in atTop, x + t • (y - x) ∈ S ∧ f (x + t • (y - x)) ≤ M) :
    f y ≤ f x := by
  have limit : Tendsto (fun s : ℝ => (1 - s) * f x + s * M) (𝓝[>] 0) (𝓝 (f x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  show f y ≤ f x
  refine ge_of_tendsto limit ?_
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually far, Ioo_mem_nhdsGT one_pos]
    with s ⟨mem, le⟩ hs
  calc f y = f ((1 - s) • x + s • (x + s⁻¹ • (y - x))) := by
        simp [hs.1.ne', sub_smul, ← add_assoc]
    _ ≤ (1 - s) * f x + s * f (x + s⁻¹ • (y - x)) :=
        hf.2 hx mem (sub_nonneg.2 hs.2.le) hs.1.le (sub_add_cancel ..)
    _ ≤ _ := by bound [hs.1]

/-- A convex function on a real vector space that is bounded above is constant. (abc-lean:
`ConvexOn.eq_of_forall_le`) -/
theorem ConvexOn.eq_of_forall_le {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {M : ℝ} (le : ∀ x, f x ≤ M) (x y : E) :
    f x = f y :=
  have all (x y) : f y ≤ f x := Paclib.ConvexOn.le_of_eventually_le_on_ray hf trivial (M := M) (by simp [le])
  (all y x).antisymm (all x y)

open _root_.Filter in
/-- A convex function on `(-∞, a]` that is bounded above near `-∞` is monotone. (abc-lean:
`ConvexOn.monotoneOn_of_eventually_le`) -/
theorem ConvexOn.monotoneOn_of_eventually_le {m : ℝ → ℝ} {a C : ℝ} (hm : ConvexOn ℝ (Set.Iic a) m)
    (le : ∀ᶠ x in atBot, m x ≤ C) :
    MonotoneOn m (Set.Iic a) := by
  have ray (y x : ℝ) (lt : y < x) : Tendsto (fun t : ℝ => x + t • (y - x)) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 lt))
  show MonotoneOn m (Set.Iic a)
  refine monotoneOn_iff_forall_lt.2 fun y _ x hx lt => ?_
  exact Paclib.ConvexOn.le_of_eventually_le_on_ray hm hx ((ray y x lt).eventually ((eventually_le_atBot a).and le))

/-- If a convex function `f` on a real vector space has `f (t v) ≤ t c` for all real `t`, then `f
(x + v) = f x + c` for every `x`. (abc-lean: `ConvexOn.apply_add_eq_of_le_on_line`) -/
theorem ConvexOn.apply_add_eq_of_le_on_line {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {v : E} {c : ℝ} (line : ∀ t : ℝ, f (t • v) ≤ t * c) (x : E) :
    f (x + v) = f x + c := by
  have convex : ConvexOn ℝ .univ fun t : ℝ => f (x + t • v) - t * c :=
    ((hf.translate_right x).comp_linearMap (.toSpanSingleton ℝ E v)).sub
      ((LinearMap.toSpanSingleton ℝ ℝ c).concaveOn convex_univ)
  have midpoint (t : ℝ) : f (x + t • v) ≤ 2⁻¹ * f ((2 : ℝ) • x) + 2⁻¹ * f ((2 * t) • v) := by
    simpa [smul_smul] using hf.2 (Set.mem_univ ((2 : ℝ) • x)) (Set.mem_univ ((2 * t) • v))
      one_half_pos.le one_half_pos.le (add_halves 1)
  have bounded (t : ℝ) : f (x + t • v) - t * c ≤ f ((2 : ℝ) • x) / 2 := by
    linarith [midpoint t, line (2 * t)]
  show f (x + v) = f x + c
  simpa [sub_eq_iff_eq_add] using Paclib.ConvexOn.eq_of_forall_le convex bounded 1 0

end Paclib
