/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Tactic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Combinatorics.SimpleGraph.Density`.
-/

namespace Paclib

open Finset _root_.SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {v : V}

/-- (crypto-notes: `SimpleGraph.card_interedges`) -/
theorem SimpleGraph.card_interedges (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    #(G.interedges S T) = ∑ v ∈ S, ∑ w ∈ T, if G.Adj v w then 1 else 0 := by
  rw [interedges_def, card_filter, sum_product]

end Paclib
