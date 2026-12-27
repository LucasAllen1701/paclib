/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Topology.Algebra.InfiniteSum.Group`.
-/

namespace Paclib

/-- (crypto-notes: `Summable.ite`) -/
theorem Summable.ite_zero {ι : Type*} {f : ι → ℝ} (hf : Summable f) (p : ι → Prop) [DecidablePred p] :
    Summable fun i => if p i then f i else 0 := by
  convert hf.indicator {i | p i} using 2 with i
  simp [Set.indicator]

end Paclib
