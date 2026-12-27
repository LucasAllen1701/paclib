/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Topology.Order.Basic`

## Found by the antiunifier

The lemmas marked "A4" are general forms of statements that repeat in Tao's measure theory companion
(`docs/A4.md`, `docs/exact-rule.md`).
-/

namespace Paclib

/-- (A4: `exists_pos`) -/
theorem Filter.Tendsto.exists_lt {ι α : Type*} [TopologicalSpace α] [LinearOrder α] [OrderTopology α] {l : Filter ι} [l.NeBot]
    {f : ι → α} {a b : α} (h : Filter.Tendsto f l (nhds b)) (hab : a < b) : ∃ i, a < f i :=
  (h.eventually_const_lt hab).exists

end Paclib
