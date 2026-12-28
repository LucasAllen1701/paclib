/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Topology.MetricSpace.ProperSpace.Lemmas`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Ultrafilter _root_.Filter _root_.Topology in
/-- In a seminormed group with compact closed balls, a family that is eventually bounded along an
ultrafilter converges along that ultrafilter. (abc-lean:
`Ultrafilter.tendsto_limUnder_of_norm_le`) -/
theorem Ultrafilter.tendsto_limUnder_of_norm_le {I F : Type*} [SeminormedAddGroup F]
    [ProperSpace F] (𝒰 : Ultrafilter I) {u : I → F} {M : ℝ} (bounded : ∀ᶠ i in 𝒰, ‖u i‖ ≤ M) :
    Tendsto u 𝒰 (𝓝 (limUnder 𝒰 u)) :=
  have ⟨a, _, ha⟩ := (isCompact_closedBall 0 M).ultrafilter_le_nhds' (𝒰.map u)
    (bounded.mono fun _ => mem_closedBall_zero_iff.2)
  tendsto_nhds_limUnder ⟨a, ha⟩

end Paclib
