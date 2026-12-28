/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Analysis.Normed.Group.Constructions`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset in
/-- The supremum norm is at most the sum of the norms of the coordinates. (abc-lean:
`pi_norm_le_sum`) -/
theorem pi_norm_le_sum {ι : Type*} {E : ι → Type*} [Fintype ι] [∀ i, SeminormedAddGroup (E i)] (x : ∀ i, E i) :
    ‖x‖ ≤ ∑ i, ‖x i‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    single_le_sum (fun j _ => norm_nonneg (x j)) (mem_univ i)

open _root_.IsUltrametricDist in
/-- An element at distance less than `‖y‖` from `y` has the same norm as `y`. (abc-lean:
`IsUltrametricDist.norm_eq_of_norm_sub_lt`) -/
theorem IsUltrametricDist.norm_eq_of_norm_sub_lt {E : Type*} [SeminormedAddGroup E]
    [IsUltrametricDist E] {x y : E} (h : ‖x - y‖ < ‖y‖) :
    ‖x‖ = ‖y‖ := by
  simpa [h.le] using norm_add_eq_max_of_norm_ne_norm h.ne

end Paclib
