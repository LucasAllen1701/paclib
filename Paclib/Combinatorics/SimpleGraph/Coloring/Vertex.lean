/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.NNRat.Floor
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `card_div_indepNum_le_chromaticNumber`, there for the chromatic number) -/
theorem SimpleGraph.Colorable.card_le_indepNum_mul {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ} (h : G.Colorable n) :
    Nat.card V ≤ G.indepNum * n := by
  classical
  cases nonempty_fintype V
  obtain ⟨c⟩ := h
  have h_isIndepSet (i : Fin n) : G.IsIndepSet ({v | c v = i} : Finset V) := fun v hv w hw _ h_adj =>
    c.valid h_adj ((Finset.mem_filter.1 hv).2.trans (Finset.mem_filter.1 hw).2.symm)
  have h_card_le : (Finset.univ : Finset V).card ≤ G.indepNum * (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_mul_card_image_of_maps_to (f := c) (fun _ _ => Finset.mem_univ _) _ fun i _ => (h_isIndepSet i).card_le_indepNum
  show Nat.card V ≤ G.indepNum * n
  simpa using h_card_le

/-- (formal-conjectures: `card_div_indepNum_le_chromaticNumber`) -/
theorem SimpleGraph.card_div_indepNum_le_chromaticNumber {V : Type*} (G : SimpleGraph V) :
    ⌈(Nat.card V / G.indepNum : ℚ≥0)⌉₊ ≤ G.chromaticNumber := by
  rcases finite_or_infinite V with _ | _
  · exact SimpleGraph.le_chromaticNumber_iff_colorable.2 fun n h => Nat.ceil_le.2
      (div_le_of_le_mul₀ (by simp) (by simp) (by exact_mod_cast (SimpleGraph.Colorable.card_le_indepNum_mul h).trans_eq (mul_comm _ _)))
  · simp

/-- (formal-conjectures: `colorable_iff_induce_eq_bot`) -/
theorem SimpleGraph.colorable_iff_exists_induce_eq_bot {V : Type*} {G : SimpleGraph V} {n : ℕ} :
    G.Colorable n ↔ ∃ c : V → Fin n, ∀ i, G.induce {v | c v = i} = ⊥ := by
  have h_induce_eq_bot_iff (c : V → Fin n) (i : Fin n) : G.induce {v | c v = i} = ⊥ ↔ ∀ v w, c v = i → c w = i → ¬G.Adj v w := by
    simp only [SimpleGraph.eq_bot_iff_forall_not_adj]
    exact ⟨fun h v w hv hw => h ⟨v, hv⟩ ⟨w, hw⟩, fun h v w => h v w v.2 w.2⟩
  show G.Colorable n ↔ ∃ c : V → Fin n, ∀ i, G.induce {v | c v = i} = ⊥
  exact ⟨fun ⟨c⟩ => ⟨c, fun i => (h_induce_eq_bot_iff c i).2 fun _ _ hv hw h => c.valid h (hv.trans hw.symm)⟩,
    fun ⟨c, hc⟩ => ⟨.mk c fun {v w} h h_eq => (h_induce_eq_bot_iff c (c v)).1 (hc _) v w rfl h_eq.symm h⟩⟩

/-- (formal-conjectures: `induce_isBipartite_iff_exists_coloring`, there for two colours) -/
theorem SimpleGraph.colorable_induce_iff {V : Type*} {G : SimpleGraph V} {s : Set V} {n : ℕ} [NeZero n] :
    (G.induce s).Colorable n ↔ ∃ c : V → Fin n, ∀ v ∈ s, ∀ w ∈ s, G.Adj v w → c v ≠ c w := by
  classical
  have h_mp (c : (G.induce s).Coloring (Fin n)) : ∃ c : V → Fin n, ∀ v ∈ s, ∀ w ∈ s, G.Adj v w → c v ≠ c w :=
    ⟨fun v => if hv : v ∈ s then c ⟨v, hv⟩ else 0, fun v hv w hw h => by
      simpa only [dite_eq_left hv, dite_eq_left hw] using c.valid (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) h⟩
  show (G.induce s).Colorable n ↔ ∃ c : V → Fin n, ∀ v ∈ s, ∀ w ∈ s, G.Adj v w → c v ≠ c w
  exact ⟨fun ⟨c⟩ => h_mp c, fun ⟨c, hc⟩ => ⟨.mk (fun v => c v) fun {v w} h => hc v v.2 w w.2 h⟩⟩

/-- Greedy colouring. (formal-conjectures: `exists_coloring_of_conflicts`, there for a symmetric relation) -/
theorem SimpleGraph.colorable_add_one_of_degree_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (h : ∀ v, G.degree v ≤ d) : G.Colorable (d + 1) := by
  classical
  have h_exists_color (c : V → Fin (d + 1)) (v : V) : ∃ i, ∀ w, G.Adj v w → c w ≠ i := by
    have h_card_lt : ((G.neighborFinset v).image c).card < (Finset.univ : Finset (Fin (d + 1))).card := by
      simpa using Nat.lt_succ_of_le (Finset.card_image_le.trans (h v))
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card h_card_lt
    exact ⟨i, fun w hw h_eq => hi (Finset.mem_image.2 ⟨w, (G.mem_neighborFinset v w).2 hw, h_eq⟩)⟩
  have h_exists (s : Finset V) : ∃ c : V → Fin (d + 1), ∀ v ∈ s, ∀ w ∈ s, G.Adj v w → c v ≠ c w := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert v s hv ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨i, hi⟩ := h_exists_color c v
      refine ⟨Function.update c v i, fun a ha b hb hab => ?_⟩
      rcases eq_or_ne a v with rfl | hav
      · rw [Function.update_self, Function.update_of_ne hab.ne']; exact (hi b hab).symm
      rcases eq_or_ne b v with rfl | hbv
      · rw [Function.update_self, Function.update_of_ne hav]; exact hi a hab.symm
      · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
        exact hc a (Finset.mem_of_mem_insert_of_ne ha hav) b (Finset.mem_of_mem_insert_of_ne hb hbv) hab
  show G.Colorable (d + 1)
  obtain ⟨c, hc⟩ := h_exists Finset.univ
  exact ⟨.mk c fun {v w} h => hc v (Finset.mem_univ v) w (Finset.mem_univ w) h⟩

end Paclib
