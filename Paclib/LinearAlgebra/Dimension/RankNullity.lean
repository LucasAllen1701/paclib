/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.LinearAlgebra.Dimension.RankNullity`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Submodule _root_.Module _root_.Function in
/-- The rank-nullity theorem for the restriction of a linear map to a subspace. (abc-lean:
`Submodule.finrank_map_add_finrank_inf_ker`) -/
theorem Submodule.finrank_map_add_finrank_inf_ker {K V V' : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [AddCommGroup V'] [Module K V'] (W : Submodule K V) [Module.Finite K W]
    (f : V →ₗ[K] V') :
    finrank K (W.map f) + finrank K ↥(W ⊓ LinearMap.ker f) = finrank K W := by
  simpa [← finrank_eq_rank, ← Nat.cast_add] using f.lift_rank_map_add_rank_inf_ker W

open _root_.Submodule _root_.Matrix _root_.Module in
/-- If `F` is an increasing chain of subspaces of `V`, then `F (j + 1) ≤ F j`, that is `F (j + 1)
= F j`, for some `j ≤ dim V`. (abc-lean: `Submodule.exists_succ_le_of_monotone`) -/
theorem Submodule.exists_succ_le_of_monotone {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {F : ℕ → Submodule K V} (mono : Monotone F) :
    ∃ j ≤ finrank K V, F (j + 1) ≤ F j := by
  have strict (grows : ∀ j ≤ finrank K V, ¬F (j + 1) ≤ F j) : StrictMonoOn (finrank K <| F ·) (.Iic (finrank K V + 1)) :=
    strictMonoOn_Iic_of_lt_succ fun j hj =>
      finrank_lt_finrank_of_lt ((mono j.le_succ).lt_of_not_ge (grows j (by omega)))
  show ∃ j ≤ finrank K V, F (j + 1) ≤ F j
  by_contra! grows
  linarith [(strict grows).Iic_id_le _ le_rfl, (F (finrank K V + 1)).finrank_le]

open _root_.Submodule _root_.Matrix _root_.Module in
/-- If `W` is a decreasing chain of subspaces of `V` and `dim V ≤ k`, then `W j ≤ W (j + 1)`, that
is `W j = W (j + 1)`, for some `j ≤ k`. (abc-lean: `Submodule.exists_le_succ_of_antitone`) -/
theorem Submodule.exists_le_succ_of_antitone {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {W : ℕ → Submodule K V} (antitone : Antitone W) {k : ℕ}
    (finrank_le : finrank K V ≤ k) :
    ∃ j ≤ k, W j ≤ W (j + 1) :=
  (exists_succ_le_of_monotone fun _ _ le => dualAnnihilator_anti (antitone le)).imp fun _ =>
    .imp (·.trans (Subspace.dual_finrank_eq.trans_le finrank_le))
      Subspace.dualAnnihilator_le_dualAnnihilator_iff.1

open _root_.LinearIndependent _root_.Module in
/-- Let `b` be a family of `n` vectors that are linearly independent over an extension `F` of `k`,
and let `V ⊆ F` have finite dimension over `k`. A space `W` of finite dimension over `k` that
contains all `c • b i` with `c ∈ V` has dimension at least `n · dim V`. (abc-lean:
`LinearIndependent.card_mul_finrank_le`) -/
theorem LinearIndependent.card_mul_finrank_le {k F M ι : Type*} [Field k] [Field F] [Algebra k F]
    [AddCommGroup M] [Module k M] [Module F M] [IsScalarTower k F M] [Fintype ι]
    {V : Submodule k F} [FiniteDimensional k V] {W : Submodule k M} {b : ι → M}
    (hb : LinearIndependent F b) [FiniteDimensional k W] (mem : ∀ c ∈ V, ∀ i, c • b i ∈ W) :
    Fintype.card ι * finrank k V ≤ finrank k W := by
  let φ : (ι → V) →ₗ[k] W :=
    ((Fintype.linearCombination F b).restrictScalars k ∘ₗ V.subtype.compLeft ι).codRestrict W
      fun c => sum_mem fun i _ => mem _ (c i).2 i
  have injective : Function.Injective φ := fun _ _ eq => Subtype.val_injective.comp_left
    (hb.fintypeLinearCombination_injective (congrArg Subtype.val eq))
  show Fintype.card ι * finrank k V ≤ finrank k W
  simpa [finrank_pi_fintype] using φ.finrank_le_finrank_of_injective injective

end Paclib
