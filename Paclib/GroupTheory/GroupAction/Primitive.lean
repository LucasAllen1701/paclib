/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.
-/
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.GroupAction.Primitive`

## From CFSG

The lemmas marked "CFSG" are adapted from AxiomMath's formalization of the classification of finite simple groups, which is under the
Apache 2.0 licence, as paclib is. `docs/cfsg.md` says how they were chosen.
-/

namespace Paclib

variable {G : Type*} [Group G]

/-- A nontrivial normal subgroup of a quasiprimitive group, such as a primitive one, is transitive. (CFSG: `GroupActions.isPretransitive_of_normal_ne_bot`) -/
theorem MulAction.isPretransitive_of_normal {X : Type*} [MulAction G X] [FaithfulSMul G X] [MulAction.IsQuasiPreprimitive G X]
    {K : Subgroup G} [K.Normal] (hK : K ≠ ⊥) : MulAction.IsPretransitive K X := by
  have h_eq_one (hfix : MulAction.fixedPoints K X = Set.univ) (g : G) (hg : g ∈ K) : g = 1 :=
    eq_of_smul_eq_smul fun x : X => ((hfix ▸ Set.mem_univ x : x ∈ MulAction.fixedPoints K X) ⟨g, hg⟩).trans (one_smul G x).symm
  have h_ne_univ : MulAction.fixedPoints K X ≠ Set.univ := fun hfix => hK ((_root_.Subgroup.eq_bot_iff_forall K).2 (h_eq_one hfix))
  show MulAction.IsPretransitive K X
  exact MulAction.IsQuasiPreprimitive.isPretransitive_of_normal h_ne_univ

end Paclib
