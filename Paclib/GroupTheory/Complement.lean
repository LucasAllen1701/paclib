/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.GroupTheory.Complement
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.Complement`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Subgroup _root_.Subgroup.IsComplement in
/-- Two representatives of the same right coset are equal. (abc-lean:
`Subgroup.IsComplement.eq_of_mul_inv_mem`) -/
theorem Subgroup.IsComplement.eq_of_mul_inv_mem {G : Type*} [Group G] {Λ : Subgroup G} {T : Set G}
    (hT : IsComplement (Λ : Set G) T) {t t' : G} (ht : t ∈ T) (ht' : t' ∈ T) (same : t * t'⁻¹ ∈ Λ)
    :
    t = t' :=
  congrArg Subtype.val <| (isComplement_iff_existsUnique_mul_inv_mem.1 hT t).unique
    (y₁ := ⟨t, ht⟩) (y₂ := ⟨t', ht'⟩) (by simp) same

open _root_.Subgroup in
/-- Let `T` represent the right cosets of `Λ`. For each `γ` there is a permutation `τ` of `T` with
`Λ t γ = Λ (τ t)`. (abc-lean: `Subgroup.IsComplement.exists_perm`) -/
theorem Subgroup.IsComplement.exists_perm {G : Type*} [Group G] {Λ : Subgroup G} {T : Set G}
    (hT : IsComplement (Λ : Set G) T) (γ : G) :
    ∃ τ : Equiv.Perm T, ∀ t : T, t * γ * (τ t : G)⁻¹ ∈ Λ := by
  let σ : Equiv.Perm (Quotient (QuotientGroup.rightRel Λ)) :=
    Quotient.congr (.mulRight γ) <| by simp [QuotientGroup.rightRel_apply, mul_assoc]
  show ∃ τ : Equiv.Perm T, ∀ t : T, t * γ * (τ t : G)⁻¹ ∈ Λ
  exact ⟨hT.rightQuotientEquiv.permCongr σ, fun t => hT.mul_inv_toRightFun_mem (t * γ)⟩

end Paclib
