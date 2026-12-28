/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected`.
-/

namespace Paclib

open Finset _root_.SimpleGraph
variable {V W : Type*} {G : SimpleGraph V} {u v : V}

/-- A function that agrees at the two ends of every edge is constant on each component. (crypto-notes:
`SimpleGraph.Reachable.apply_eq`) -/
theorem SimpleGraph.Reachable.apply_eq {f : V → W} (r : G.Reachable u v) (h : ∀ ⦃a b⦄, G.Adj a b → f a = f b) : f u = f v := by
  have h_cons {u' v' w : V} (a : G.Adj u' v') (ih : f v' = f w) : f u' = f w := (h a).trans ih
  have walk (p : G.Walk u v) : f u = f v := by
    clear r
    induction p with
    | nil => rfl
    | cons a _ ih => exact h_cons a ih
  show f u = f v
  obtain ⟨p⟩ := r
  exact walk p

/-- A walk that leaves a set uses an edge that leaves it. (crypto-notes: `SimpleGraph.Reachable.exists_boundary_edge`)
-/
theorem SimpleGraph.Reachable.exists_mem_exists_notMem_and_adj (r : G.Reachable u v) {S : Set V} (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  show ∃ a ∈ S, ∃ b ∉ S, G.Adj a b
  obtain ⟨p⟩ := r
  obtain ⟨d, -, h, h'⟩ := p.exists_boundary_dart S hu hv
  exact ⟨_, h, _, h', d.adj⟩

end Paclib
