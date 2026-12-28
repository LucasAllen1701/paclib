/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
Copyright 2025 The Formal Conjectures Authors.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Combinatorics.SimpleGraph.Acyclic`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- At most one edge of a path meets its first vertex. (formal-conjectures: `path_start_unique_edge`) -/
theorem SimpleGraph.Walk.IsPath.eq_of_mem_edges {V : Type*} {G : SimpleGraph V} {u v w x : V} {p : G.Walk u v} (hp : p.IsPath)
    (hw : s(u, w) ∈ p.edges) (hx : s(u, x) ∈ p.edges) : w = x := by
  have h_eq {c y : V} {h : G.Adj u c} {q : G.Walk c v} (hp : (SimpleGraph.Walk.cons h q).IsPath)
      (hy : s(u, y) ∈ (SimpleGraph.Walk.cons h q).edges) : y = c :=
    Sym2.congr_right.1 ((List.mem_cons.1 hy).resolve_right fun h' =>
      ((SimpleGraph.Walk.cons_isPath_iff h q).1 hp).2 (q.fst_mem_support_of_mem_edges h'))
  have h_of_mem_edges_nil (hw : s(u, w) ∈ (SimpleGraph.Walk.nil : G.Walk u u).edges) : w = x := by
    simp at hw
  have h_cons {v' : V} (h : G.Adj u v') (q : G.Walk v' v) (hp : (SimpleGraph.Walk.cons h q).IsPath)
      (hw : s(u, w) ∈ (SimpleGraph.Walk.cons h q).edges) (hx : s(u, x) ∈ (SimpleGraph.Walk.cons h q).edges) : w = x :=
    (h_eq hp hw).trans (h_eq hp hx).symm
  show w = x
  cases p with
  | nil => exact h_of_mem_edges_nil hw
  | cons h q => exact h_cons h q hp hw hx

/-- Any two vertices of a walk are joined by a path inside the walk. (formal-conjectures: `exists_subpath_between`, there for a
path, and with a direction) -/
theorem SimpleGraph.Walk.exists_isPath_edges_subset_edges {V : Type*} {G : SimpleGraph V} {u v a b : V} (p : G.Walk u v)
    (ha : a ∈ p.support) (hb : b ∈ p.support) :
    ∃ q : G.Walk a b, q.IsPath ∧ q.support ⊆ p.support ∧ q.edges ⊆ p.edges := by
  classical
  let q := (p.takeUntil a ha).reverse.append (p.takeUntil b hb)
  have h_support (x : V) (hx : x ∈ q.support) : x ∈ (p.takeUntil a ha).support ∨ x ∈ (p.takeUntil b hb).support := by
    simpa only [q, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse, List.mem_reverse] using hx
  have h_edges (x : Sym2 V) (hx : x ∈ q.edges) : x ∈ (p.takeUntil a ha).edges ∨ x ∈ (p.takeUntil b hb).edges := by
    simpa only [q, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse, List.mem_append, List.mem_reverse] using hx
  have h_support_subset : q.support ⊆ p.support := fun x hx =>
    (h_support x hx).elim (p.support_takeUntil_subset_support ha ·) (p.support_takeUntil_subset_support hb ·)
  have h_edges_subset : q.edges ⊆ p.edges := fun x hx =>
    (h_edges x hx).elim (p.edges_takeUntil_subset_edges ha ·) (p.edges_takeUntil_subset_edges hb ·)
  show ∃ q : G.Walk a b, q.IsPath ∧ q.support ⊆ p.support ∧ q.edges ⊆ p.edges
  exact ⟨q.bypass, q.bypass_isPath, List.Subset.trans q.support_bypass_subset_support h_support_subset,
    List.Subset.trans q.edges_bypass_subset_edges h_edges_subset⟩

/-- (formal-conjectures: `tree_edge_mem_of_center_mem`, there for a path in a tree) -/
theorem SimpleGraph.IsAcyclic.mem_edges_of_adj {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) {u v a b : V}
    {p : G.Walk u v} (h : G.Adj a b) (ha : a ∈ p.support) (hb : b ∈ p.support) : s(a, b) ∈ p.edges := by
  have h_eq {q : G.Walk a b} (hq : q.IsPath) : q = h.toWalk :=
    congrArg Subtype.val ((hG.subsingleton_path a b).elim ⟨q, hq⟩ (.singleton h))
  show s(a, b) ∈ p.edges
  obtain ⟨q, hq, _, h_edges⟩ := SimpleGraph.Walk.exists_isPath_edges_subset_edges p ha hb
  exact h_edges (by simp [h_eq hq])

/-- (formal-conjectures: `tree_center_mem_support`, there for a path in a tree) -/
theorem SimpleGraph.IsAcyclic.mem_support_of_adj_of_adj {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) {u v a b c : V}
    {p : G.Walk u v} (hca : G.Adj c a) (hcb : G.Adj c b) (hab : a ≠ b) (ha : a ∈ p.support) (hb : b ∈ p.support) :
    c ∈ p.support := by
  have h_isPath : (SimpleGraph.Walk.cons hca.symm hcb.toWalk).IsPath := by
    simp [hca.ne', hab, hcb.ne]
  have h_eq {q : G.Walk a b} (hq : q.IsPath) : q = .cons hca.symm hcb.toWalk :=
    congrArg Subtype.val ((hG.subsingleton_path a b).elim ⟨q, hq⟩ ⟨_, h_isPath⟩)
  show c ∈ p.support
  obtain ⟨q, hq, h_support, _⟩ := SimpleGraph.Walk.exists_isPath_edges_subset_edges p ha hb
  exact h_support (by simp [h_eq hq])

/-- A vertex with one neighbour in an induced tree can be added to it. (formal-conjectures: `IsTree.induce_insert_of_unique_adj`,
there for finite sets) -/
theorem SimpleGraph.IsTree.induce_insert {V : Type*} {G : SimpleGraph V} {s : Set V} {a b : V} (h : (G.induce s).IsTree)
    (hb : b ∈ s) (hab : G.Adj a b) (h_eq : ∀ c ∈ s, G.Adj a c → c = b) : (G.induce (insert a s)).IsTree := by
  classical
  have h_unique {r : G.Walk a a} (h_mem : ∀ w ∈ r.support, w ∈ insert a s) {w : V} (h_adj : G.Adj a w) (hw : w ∈ r.support) :
      w = b :=
    h_eq w ((h_mem w hw).resolve_left h_adj.ne') h_adj
  have h_not_isCycle_self {r : G.Walk a a} (h_mem : ∀ w ∈ r.support, w ∈ insert a s) : ¬r.IsCycle := fun hr =>
    hr.snd_ne_penultimate ((h_unique h_mem (r.adj_snd hr.not_nil) (r.getVert_mem_support 1)).trans
      (h_unique h_mem (r.adj_penultimate hr.not_nil).symm (r.getVert_mem_support (r.length - 1))).symm)
  have h_notMem {v : V} {q : G.Walk v v} (hq : q.IsCycle) (h_mem : ∀ w ∈ q.support, w ∈ insert a s) : a ∉ q.support := fun haq =>
    h_not_isCycle_self (r := q.rotate a haq) (fun w hw => h_mem w ((q.mem_support_rotate_iff a haq).1 hw)) (hq.rotate haq)
  have h_not_isCycle {v : V} {q : G.Walk v v} (h_mem : ∀ w ∈ q.support, w ∈ insert a s) : ¬q.IsCycle := fun hq =>
    h.isAcyclic _ ((SimpleGraph.Walk.isCycle_map_iff_of_injective (SimpleGraph.Embedding.induce (G := G) s).injective).1
      ((SimpleGraph.Walk.map_induce q fun w hw => (h_mem w hw).resolve_left fun h' => h_notMem hq h_mem (h' ▸ hw)).symm ▸ hq))
  have h_mem_map {v : ↥(insert a s)} (c : (G.induce (insert a s)).Walk v v) (w : V)
      (hw : w ∈ (c.map (SimpleGraph.Embedding.induce (insert a s)).toHom).support) : w ∈ insert a s := by
    obtain ⟨w', _, rfl⟩ := List.mem_map.1 ((SimpleGraph.Walk.support_map _ c) ▸ hw)
    exact w'.2
  have h_isAcyclic : (G.induce (insert a s)).IsAcyclic := fun v c hc => h_not_isCycle (h_mem_map c)
    ((SimpleGraph.Walk.isCycle_map_iff_of_injective (SimpleGraph.Embedding.induce (G := G) (insert a s)).injective).2 hc)
  have h_connected : (G.induce (insert a s)).Connected :=
    SimpleGraph.connected_induce_union (s := {a}) (v := a) (w := b) .of_subsingleton h.connected.preconnected rfl hb hab
  show (G.induce (insert a s)).IsTree
  exact ⟨h_connected, h_isAcyclic⟩

/-- (formal-conjectures: `Connected.exists_adj_finset_compl`, there for a finite set) -/
theorem SimpleGraph.Preconnected.exists_adj_of_nonempty_of_ne_univ {V : Type*} {G : SimpleGraph V} (hG : G.Preconnected) {s : Set V}
    (hs : s.Nonempty) (hs' : s ≠ Set.univ) : ∃ a ∈ s, ∃ b ∉ s, G.Adj a b := by
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem s).1 hs'
  obtain ⟨p⟩ := hG u v
  obtain ⟨d, _, hd, hd'⟩ := p.exists_boundary_dart s hu hv
  exact ⟨d.fst, hd, d.snd, hd', d.adj⟩

/-- The vertices of a shortest walk induce a tree. (formal-conjectures: `Walk.induce_support_isTree_of_length_eq_dist`) -/
theorem SimpleGraph.Walk.isTree_induce_support {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) : (G.induce {w | w ∈ p.support}).IsTree := by
  have h_nil (u : V) : {w | w ∈ (SimpleGraph.Walk.nil : G.Walk u u).support} = {u} := by
    ext
    simp
  have h_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
      {x | x ∈ (SimpleGraph.Walk.cons h p).support} = insert u {x | x ∈ p.support} := by
    ext
    simp
  have h_length_le {u v w : V} {h : G.Adj u v} {p : G.Walk v w} (hp : (SimpleGraph.Walk.cons h p).length = G.dist u w) {i : ℕ}
      (hi : G.Adj u (p.getVert i)) : p.length + 1 ≤ p.length - i + 1 := by
    simpa only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.drop_length] using hp.trans_le (G.dist_le (.cons hi (p.drop i)))
  have h_eq_zero {l i : ℕ} (hi : i ≤ l) (h : l + 1 ≤ l - i + 1) : i = 0 := by
    omega
  have h_eq {u v w x : V} {h : G.Adj u v} {p : G.Walk v w} (hp : (SimpleGraph.Walk.cons h p).length = G.dist u w)
      (hx : x ∈ p.support) (hux : G.Adj u x) : x = v := by
    obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hx
    exact (congrArg p.getVert (h_eq_zero hi (h_length_le hp hux))).trans p.getVert_zero
  have h_isTree_nil (u' : V) : (G.induce {w | w ∈ (SimpleGraph.Walk.nil : G.Walk u' u').support}).IsTree :=
    h_nil _ ▸ SimpleGraph.IsTree.of_subsingleton
  have h_isTree_cons {u' v' w : V} (h : G.Adj u' v') (p : G.Walk v' w)
      (ih : p.length = G.dist v' w → (G.induce {w | w ∈ p.support}).IsTree)
      (hp : (SimpleGraph.Walk.cons h p).length = G.dist u' w) : (G.induce {w | w ∈ (SimpleGraph.Walk.cons h p).support}).IsTree :=
    h_cons h p ▸ SimpleGraph.IsTree.induce_insert
      (ih (SimpleGraph.length_eq_dist_of_subwalk hp (SimpleGraph.Walk.isSubwalk_cons p h))) p.start_mem_support h
      fun _ hx hux => h_eq hp hx hux
  show (G.induce {w | w ∈ p.support}).IsTree
  induction p with
  | nil => exact h_isTree_nil _
  | cons h p ih => exact h_isTree_cons h p ih hp

/-- (formal-conjectures: `Connected.exists_induced_tree_containing_pair`) -/
theorem SimpleGraph.Reachable.exists_isTree_induce {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Reachable u v) :
    ∃ s : Set V, s.Finite ∧ u ∈ s ∧ v ∈ s ∧ (G.induce s).IsTree := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  exact ⟨{w | w ∈ p.support}, p.support.finite_toSet, p.start_mem_support, p.end_mem_support,
    SimpleGraph.Walk.isTree_induce_support p hp⟩

end Paclib
