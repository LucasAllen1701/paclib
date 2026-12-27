/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Topology.Algebra.InfiniteSum.Defs`.
-/

namespace Paclib

/-- (crypto-notes: `HasSum.congr_value`) -/
theorem HasSum.congr_value {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M] {f : ι → M} {a b : M} (h : HasSum f a)
    (e : a = b) : HasSum f b := e ▸ h

end Paclib
