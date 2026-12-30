/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/constantterm/gln (commit 9924a35), Apache 2.0.
-/
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.Finiteness`

## From gln

The lemmas marked "gln" are adapted from the folder `ForMathlib` of constantterm's gln, which is under the Apache 2.0 licence, as paclib is.
`docs/gln.md` says how they were chosen.
-/

namespace Paclib

variable {G H : Type*} [Group G] [Group H]

/-- A subgroup is finitely generated if its image under a homomorphism and its intersection with the kernel are. Mathlib has this for
modules (`Submodule.fg_of_fg_map_of_fg_inf_ker`). (gln: `GroupIndex.fg_of_ker_fg_of_range_fg`, for the whole group, if it is commutative) -/
theorem Subgroup.fg_of_fg_map_of_fg_inf_ker (f : G →* H) {K : Subgroup G} (h_map : (K.map f).FG) (h_ker : (K ⊓ f.ker).FG) : K.FG := by
  have h_subset (S : Set H) (hS : _root_.Subgroup.closure S = K.map f) : S ⊆ f '' K := (_root_.Subgroup.closure_le (K.map f)).1 hS.le
  have h_exists (S : Set H) (hS : _root_.Subgroup.closure S = K.map f) (h : S.Finite) :
      ∃ T ⊆ (K : Set G), T.Finite ∧ f '' T = S :=
    (Set.exists_subset_image_finite_and (p := fun s => s = S)).1 ⟨S, h_subset S hS, h, rfl⟩
  have h_exists_mem (T : Set G) (h : (_root_.Subgroup.closure T).map f = K.map f) (x : G) (hx : x ∈ K) :
      ∃ y ∈ _root_.Subgroup.closure T, f y = f x :=
    _root_.Subgroup.mem_map.1 (h ▸ _root_.Subgroup.mem_map_of_mem f hx)
  have h_mem (T : Set G) (hT : T ⊆ K) (x : G) (hx : x ∈ K) (y : G) (hy : y ∈ _root_.Subgroup.closure T) (h : f y = f x) :
      x ∈ _root_.Subgroup.closure T ⊔ K ⊓ f.ker := by
    rw [← mul_inv_cancel_left y x]
    exact _root_.Subgroup.mul_mem_sup hy ⟨K.mul_mem (K.inv_mem ((_root_.Subgroup.closure_le K).2 hT hy)) hx, by simp [h]⟩
  have h_le (T : Set G) (hT : T ⊆ K) (h : (_root_.Subgroup.closure T).map f = K.map f) : K ≤ _root_.Subgroup.closure T ⊔ K ⊓ f.ker := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := h_exists_mem T h x hx
    exact h_mem T hT x hx y hy hxy
  have h_eq (T : Set G) (hT : T ⊆ K) (h : (_root_.Subgroup.closure T).map f = K.map f) : _root_.Subgroup.closure T ⊔ K ⊓ f.ker = K :=
    le_antisymm (sup_le ((_root_.Subgroup.closure_le K).2 hT) inf_le_left) (h_le T hT h)
  have h_fg (S : Set H) (hS : _root_.Subgroup.closure S = K.map f) (T : Set G) (hT : T ⊆ K) (h : T.Finite) (hTS : f '' T = S) : K.FG :=
    h_eq T hT (by rw [MonoidHom.map_closure, hTS, hS]) ▸ _root_.Subgroup.FG.sup ((_root_.Subgroup.fg_iff _).2 ⟨T, rfl, h⟩) h_ker
  show K.FG
  obtain ⟨S, hS, h_finite⟩ := (_root_.Subgroup.fg_iff _).1 h_map
  obtain ⟨T, hT, hT', hTS⟩ := h_exists S hS h_finite
  exact h_fg S hS T hT hT' hTS

/-- A group with a finitely generated subgroup of finite index is finitely generated. The converse is Schreier's lemma,
`Subgroup.fg_of_index_ne_zero`. (gln: `GroupIndex.fg_of_subgroup_fg_of_index_ne_zero`, for commutative groups) -/
theorem Group.fg_of_fg_of_finiteIndex {K : Subgroup G} [K.FiniteIndex] (hK : K.FG) : Group.FG G := by
  have h_mem (x : G) : x ∈ K ⊔ _root_.Subgroup.closure (Set.range (Quotient.out : G ⧸ K → G)) := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K x
    exact eq_mul_inv_of_mul_eq hk.symm ▸ mul_mem (_root_.Subgroup.mem_sup_right (_root_.Subgroup.subset_closure ⟨_, rfl⟩))
      (_root_.Subgroup.mem_sup_left (inv_mem k.2))
  have h_top : K ⊔ _root_.Subgroup.closure (Set.range (Quotient.out : G ⧸ K → G)) = ⊤ := (_root_.Subgroup.eq_top_iff' _).2 h_mem
  have h_finite : Finite (G ⧸ K) := _root_.Subgroup.finite_quotient_of_finiteIndex
  show Group.FG G
  rw [_root_.Group.fg_def, ← h_top]
  exact hK.sup ((_root_.Subgroup.fg_iff _).2 ⟨_, rfl, Set.finite_range _⟩)

end Paclib
