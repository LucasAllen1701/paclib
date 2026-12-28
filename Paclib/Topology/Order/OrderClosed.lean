/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Topology.Order.OrderClosed`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Asymptotics _root_.Filter in
/-- **The tensor power trick.** Let `r i` tend to infinity along a filter, and let the error `e i`
be `o(r i)`. If `r i * a ≤ r i * b + e i` holds frequently, then `a ≤ b`. (abc-lean:
`le_of_frequently_mul_le_add_of_isLittleO`) -/
theorem le_of_frequently_mul_le_add_of_isLittleO {ι : Type*} {l : Filter ι} {r e : ι → ℝ}
    {a b : ℝ} (hr : Tendsto r l atTop) (he : e =o[l] r) (h : ∃ᶠ i in l, r i * a ≤ r i * b + e i) :
    a ≤ b := by
  have divided : ∃ᶠ i in l, a - b ≤ e i / r i :=
    h.mp ((hr.eventually_gt_atTop 0).mono fun i pos le => (le_div_iff₀ pos).2 (by linarith))
  show a ≤ b
  exact sub_nonpos.1 (ge_of_tendsto_of_frequently he.tendsto_div_nhds_zero divided)

open _root_.Asymptotics _root_.Filter in
/-- If `r i` tends to infinity along a filter and `r i * a ≤ r i * b + c` holds frequently, then
`a ≤ b`. (abc-lean: `le_of_frequently_mul_le_add`) -/
theorem le_of_frequently_mul_le_add {ι : Type*} {l : Filter ι} {r : ι → ℝ} {a b c : ℝ}
    (hr : Tendsto r l atTop) (h : ∃ᶠ i in l, r i * a ≤ r i * b + c) :
    a ≤ b :=
  le_of_frequently_mul_le_add_of_isLittleO hr ((isLittleO_const_id_atTop c).comp_tendsto hr) h

/-- If `n a ≤ n b + c` for all natural numbers `n`, then `a ≤ b`. (abc-lean:
`le_of_forall_nat_mul_le_add`) -/
theorem le_of_forall_nat_mul_le_add {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] {a b c : K}
    (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra! hab
  obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.2 hab) c
  exact (h n).not_gt (lt_sub_iff_add_lt'.1 (by simpa [mul_sub] using hn))

end Paclib
