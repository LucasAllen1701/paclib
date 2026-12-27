/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Combinatorics.SimpleGraph.Clique`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `indepNum_of_isEmpty`) -/
theorem SimpleGraph.indepNum_eq_zero {V : Type*} [IsEmpty V] (G : SimpleGraph V) : G.indepNum = 0 := by
  simp [SimpleGraph.indepNum, SimpleGraph.isNIndepSet_iff, Subsingleton.elim _ (∅ : Finset V)]

/-- (formal-conjectures: `indepNum_pos`) -/
theorem SimpleGraph.indepNum_pos {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) : 0 < G.indepNum := by
  cases nonempty_fintype V
  exact Nat.lt_of_lt_of_le (by simp) (SimpleGraph.IsIndepSet.card_le_indepNum (G := G) (t := {Classical.arbitrary V}) (by simp))

/-- (formal-conjectures: `CliqueFree.cliqueNum_le_two`, there for `n = 3`) -/
theorem SimpleGraph.cliqueNum_lt_iff {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ} : G.cliqueNum < n ↔ G.CliqueFree n := by
  have h_not_cliqueFree : ¬G.CliqueFree G.cliqueNum := fun h => G.exists_isNClique_cliqueNum.elim h
  show G.cliqueNum < n ↔ G.CliqueFree n
  exact ⟨fun h s hs => (hs.card_eq.symm.trans_le hs.isClique.card_le_cliqueNum).not_gt h,
    fun h => lt_of_not_ge fun h' => h_not_cliqueFree (h.mono h')⟩

/-- (formal-conjectures: `cliqueNum_map_equiv`, there for the image under an equivalence) -/
theorem SimpleGraph.cliqueNum_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.cliqueNum = H.cliqueNum := by
  have h_cliqueFree_iff (n : ℕ) : H.CliqueFree n ↔ G.CliqueFree n :=
    ⟨SimpleGraph.CliqueFree.comap ⟨e.toCopy⟩, SimpleGraph.CliqueFree.comap ⟨e.symm.toCopy⟩⟩
  have h_exists_iff (n : ℕ) : (∃ s, G.IsNClique n s) ↔ ∃ s, H.IsNClique n s := by
    simpa only [SimpleGraph.CliqueFree, ← not_exists, not_iff_not] using (h_cliqueFree_iff n).symm
  show G.cliqueNum = H.cliqueNum
  exact congrArg sSup (Set.ext h_exists_iff)

end Paclib
