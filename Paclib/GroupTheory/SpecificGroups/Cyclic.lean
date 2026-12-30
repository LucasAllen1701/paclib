/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/constantterm/gln (commit 9924a35), Apache 2.0.
-/
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.SpecificGroups.Cyclic`

## From gln

The lemmas marked "gln" are adapted from the folder `ForMathlib` of constantterm's gln, which is under the Apache 2.0 licence, as paclib is.
`docs/gln.md` says how they were chosen.
-/

namespace Paclib

/-- **Extension of a homomorphism along a cyclic quotient.** Let `N` be a normal subgroup of `G` with a cyclic quotient, and `ψ` a
homomorphism from `N` to a commutative group that does not change under conjugation by `G`. If every element of that group has an `n`-th
root, where `n` is the index of `N`, then `ψ` extends to `G`. If the index is infinite, no roots are needed. (gln:
`GroupIndex.exists_character_extend_of_isCyclic`, for a finite quotient and homomorphisms to `ℂˣ`) -/
theorem MonoidHom.exists_domRestrict_eq_of_isCyclic {G U : Type*} [Group G] [CommGroup U] {N : Subgroup G} [N.Normal]
    [IsCyclic (G ⧸ N)] (ψ : N →* U) (hψ : ∀ g x, ψ (MulAut.conjNormal g x) = ψ x) (hU : N.index ≠ 0 → ∀ u : U, ∃ v, v ^ N.index = u) :
    ∃ φ : G →* U, φ.domRestrict N = ψ := by
  have h_pow_mem (g : G) : g ^ N.index ∈ N := N.pow_index_mem g
  have h_exists_of_eq_zero (g : G) (h : N.index = 0) : ∃ v, v ^ N.index = ψ ⟨g ^ N.index, h_pow_mem g⟩ := by
    simp only [h, pow_zero]
    exact ⟨1, (map_one ψ).symm⟩
  have h_exists (g : G) : ∃ v, v ^ N.index = ψ ⟨g ^ N.index, h_pow_mem g⟩ := by
    by_cases h : N.index = 0
    · exact h_exists_of_eq_zero g h
    · exact hU h _
  let θ (g : G) : Multiplicative ℤ →* MulAut N := (MulAut.conjNormal : G →* MulAut N).comp (zpowersHom G g)
  let p (g : G) : N ⋊[θ g] Multiplicative ℤ →* G := SemidirectProduct.lift N.subtype (zpowersHom G g) fun i => MonoidHom.ext fun x => by
    simp only [θ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.subtype_apply, MulAut.conjNormal_apply, MulAut.conj_apply]
  let F (g : G) (v : U) : N ⋊[θ g] Multiplicative ℤ →* U := SemidirectProduct.lift ψ (zpowersHom U v) fun i => MonoidHom.ext fun x => by
    simp only [θ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hψ, MulAut.conj_apply, mul_inv_cancel_comm]
  have h_p (g : G) (x : N) (i : Multiplicative ℤ) : p g ⟨x, i⟩ = x * g ^ i.toAdd := rfl
  have h_F (g : G) (v : U) (x : N) (i : Multiplicative ℤ) : F g v ⟨x, i⟩ = ψ x * v ^ i.toAdd := rfl
  have h_mul_inv_mem (g x : G) (i : ℤ) (hi : (g : G ⧸ N) ^ i = x) : x * (g ^ i)⁻¹ ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow, hi, mul_inv_cancel]
  have h_surjective (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers (g : G ⧸ N)) : Function.Surjective (p g) := by
    intro x
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
    exact ⟨⟨⟨_, h_mul_inv_mem g x i hi⟩, Multiplicative.ofAdd i⟩, by simp [h_p]⟩
  have h_zpow_eq_one (g : G) (x : N) (i : ℤ) (h : x * g ^ i = 1) : (g : G ⧸ N) ^ i = 1 := by
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff, eq_inv_of_mul_eq_one_right h]
    exact inv_mem x.2
  have h_dvd (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers (g : G ⧸ N)) (x : N) (i : ℤ) (h : x * g ^ i = 1) : (N.index : ℤ) ∣ i := by
    rw [Subgroup.index, ← orderOf_eq_card_of_forall_mem_zpowers hg]
    exact orderOf_dvd_iff_zpow_eq_one.2 (h_zpow_eq_one g x i h)
  have h_eq_zpow (g : G) (x : N) (k : ℤ) (h : x * g ^ ((N.index : ℤ) * k) = 1) : x = (⟨g ^ N.index, h_pow_mem g⟩ : N) ^ (-k) :=
    Subtype.ext (by simpa [zpow_mul] using eq_inv_of_mul_eq_one_left h)
  have h_mul_eq_one (g : G) (v : U) (hv : v ^ N.index = ψ ⟨g ^ N.index, h_pow_mem g⟩) (x : N) (k : ℤ)
      (h : x * g ^ ((N.index : ℤ) * k) = 1) : ψ x * v ^ ((N.index : ℤ) * k) = 1 := by
    rw [h_eq_zpow g x k h, map_zpow, ← hv, zpow_mul, zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero]
  have h_ker_le (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers (g : G ⧸ N)) (v : U) (hv : v ^ N.index = ψ ⟨g ^ N.index, h_pow_mem g⟩) :
      (p g).ker ≤ (F g v).ker := by
    rintro ⟨x, i⟩ hx
    obtain ⟨k, hk⟩ := h_dvd g hg x i.toAdd hx
    exact (h_F g v x i).trans (hk ▸ h_mul_eq_one g v hv x k (hk ▸ hx))
  have h_exists_eq (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers (g : G ⧸ N)) (v : U) (hv : v ^ N.index = ψ ⟨g ^ N.index, h_pow_mem g⟩) :
      ∃ φ : G →* U, φ.domRestrict N = ψ :=
    ⟨(p g).liftOfSurjective (h_surjective g hg) ⟨F g v, h_ker_le g hg v hv⟩, MonoidHom.ext fun x => by
      simpa [h_p, h_F] using (p g).liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv (h_surjective g hg))
        ⟨F g v, h_ker_le g hg v hv⟩ ⟨x, 1⟩⟩
  show ∃ φ : G →* U, φ.domRestrict N = ψ
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := G ⧸ N)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨v, hv⟩ := h_exists g
  exact h_exists_eq g hq v hv

end Paclib
