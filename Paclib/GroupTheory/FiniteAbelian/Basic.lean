/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/constantterm/gln (commit 9924a35), Apache 2.0.
-/
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic
import Paclib.Algebra.BigOperators.Intervals

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.FiniteAbelian.Basic`

## From gln

The lemmas marked "gln" are adapted from the folder `ForMathlib` of constantterm's gln, which is under the Apache 2.0 licence, as paclib is.
`docs/gln.md` says how they were chosen.
-/

namespace Paclib

variable {M : Type*} [CommGroup M]

/-- A subgroup of a finitely generated commutative group is finitely generated. (gln: `GroupIndex.subgroup_fg_of_commGroup_fg`) -/
theorem Subgroup.fg_of_commGroup [Group.FG M] (K : Subgroup M) : K.FG := by
  have h_finite : Module.Finite ℤ (Additive M) := Module.Finite.iff_addGroup_fg.2 inferInstance
  have h_fg : (AddSubgroup.toIntSubmodule K.toAddSubgroup).toAddSubgroup.FG := Submodule.fg_toAddSubgroup (IsNoetherian.noetherian _)
  show K.FG
  exact (_root_.Subgroup.fg_iff_add_fg K).2 (by simpa using h_fg)

/-- If `K` contains the `n`-th powers of the elements of a finitely generated subgroup `L`, then `K ⊓ L` has finite index in `L`. (gln:
`GroupIndex.relIndex_ne_zero_of_pow_mem`, for a finitely generated group) -/
theorem Subgroup.relIndex_ne_zero_of_pow_mem {K L : Subgroup M} (hL : L.FG) {n : ℕ} (hn : n ≠ 0) (h : ∀ x ∈ L, x ^ n ∈ K) :
    K.relIndex L ≠ 0 := by
  have h_le : L.map (powMonoidHom n) ≤ K := _root_.Subgroup.map_le_iff_le_comap.2 h
  have h_ne_zero : (L.map (powMonoidHom n)).relIndex L ≠ 0 :=
    (_root_.Subgroup.isFiniteRelIndex_map_powMonoidHom_of_fg hL hn).relIndex_ne_zero
  have h_dvd : K.relIndex L ∣ (L.map (powMonoidHom n)).relIndex L := _root_.Subgroup.relIndex_dvd_of_le_left L h_le
  show K.relIndex L ≠ 0
  exact ne_zero_of_dvd_ne_zero h_ne_zero h_dvd

/-!
### The action of a cyclic group

A homomorphism `σ` from a commutative group to itself with `σ^[n] = id` is an action of the cyclic group of order `n`. Its Herbrand
quotient is about the two homomorphisms `d x = σ x / x` and `N x = ∏ i < n, σ^[i] x`: the group of the fixed points modulo the norms is
`d.ker` modulo `N.range`, and the first cohomology group is `N.ker` modulo `d.range`. `Paclib.GroupTheory.Index` has the lemmas on Herbrand
quotients.
-/

section
variable {σ d N : M →* M} {n : ℕ}

/-- (gln: `HerbrandQuotient.range_normMap_le_ker_diffMap`) -/
theorem MonoidHom.range_norm_le_ker (hσ : ∀ x, σ^[n] x = x) (hd : ∀ x, d x = σ x / x) (hN : ∀ x, N x = ∏ i ∈ Finset.range n, σ^[i] x) :
    N.range ≤ d.ker := by
  rintro _ ⟨x, rfl⟩
  rw [MonoidHom.mem_ker, hd, hN, Finset.map_prod_range_iterate_div_prod_range, hσ, div_self']

/-- (gln: `HerbrandQuotient.range_diffMap_le_ker_normMap`) -/
theorem MonoidHom.range_le_ker_norm (hσ : ∀ x, σ^[n] x = x) (hd : ∀ x, d x = σ x / x) (hN : ∀ x, N x = ∏ i ∈ Finset.range n, σ^[i] x) :
    d.range ≤ N.ker := by
  rintro _ ⟨x, rfl⟩
  rw [MonoidHom.mem_ker, hd, hN, Finset.prod_range_iterate_div, hσ, div_self']

/-- The quotient `σ^[i] x / x` is again of the form `σ y / y`. -/
theorem MonoidHom.iterate_div_mem_range (hd : ∀ x, d x = σ x / x) (i : ℕ) (x : M) : σ^[i] x / x ∈ d.range :=
  ⟨∏ j ∈ Finset.range i, σ^[j] x, by rw [hd, Finset.map_prod_range_iterate_div_prod_range]⟩

/-- The norm of `x` is `x ^ n`, up to a factor of the form `σ y / y`. -/
theorem MonoidHom.prod_range_iterate_div_pow_mem_range (hd : ∀ x, d x = σ x / x) (n : ℕ) (x : M) :
    (∏ i ∈ Finset.range n, σ^[i] x) / x ^ n ∈ d.range := by
  have h_eq : (∏ i ∈ Finset.range n, σ^[i] x) / x ^ n = ∏ i ∈ Finset.range n, σ^[i] x / x := by simp
  have h_prod_mem : ∏ i ∈ Finset.range n, σ^[i] x / x ∈ d.range := prod_mem fun i _ => MonoidHom.iterate_div_mem_range hd i x
  show (∏ i ∈ Finset.range n, σ^[i] x) / x ^ n ∈ d.range
  exact h_eq ▸ h_prod_mem

/-- In a finitely generated group, the norms have finite index in the fixed points. (gln:
`HerbrandQuotient.cardH0_ne_zero_and_cardH1_ne_zero`, for `σ^[n] = id`) -/
theorem MonoidHom.relIndex_range_norm_ne_zero [Group.FG M] (hn : n ≠ 0) (hd : ∀ x, d x = σ x / x)
    (hN : ∀ x, N x = ∏ i ∈ Finset.range n, σ^[i] x) : N.range.relIndex d.ker ≠ 0 := by
  have h_eq (x : M) (hx : x ∈ d.ker) : σ x = x := div_eq_one.1 ((hd x).symm.trans hx)
  have h_norm (x : M) (hx : x ∈ d.ker) : N x = x ^ n := by simp [hN, Function.iterate_fixed (h_eq x hx)]
  have h_fg : d.ker.FG := Subgroup.fg_of_commGroup d.ker
  have h_pow_mem (x : M) (hx : x ∈ d.ker) : x ^ n ∈ N.range := ⟨x, h_norm x hx⟩
  show N.range.relIndex d.ker ≠ 0
  exact Subgroup.relIndex_ne_zero_of_pow_mem h_fg hn h_pow_mem

/-- In a finitely generated group, the elements `σ x / x` have finite index in the kernel of the norm. (gln:
`HerbrandQuotient.cardH0_ne_zero_and_cardH1_ne_zero`, for `σ^[n] = id`) -/
theorem MonoidHom.relIndex_ker_norm_ne_zero [Group.FG M] (hn : n ≠ 0) (hd : ∀ x, d x = σ x / x)
    (hN : ∀ x, N x = ∏ i ∈ Finset.range n, σ^[i] x) : d.range.relIndex N.ker ≠ 0 := by
  have h_fg : N.ker.FG := Subgroup.fg_of_commGroup N.ker
  have h_inv_mem (x : M) (hx : x ∈ N.ker) : (x ^ n)⁻¹ ∈ d.range := by
    simpa [← hN, MonoidHom.mem_ker.1 hx] using MonoidHom.prod_range_iterate_div_pow_mem_range hd n x
  have h_pow_mem (x : M) (hx : x ∈ N.ker) : x ^ n ∈ d.range := inv_mem_iff.1 (h_inv_mem x hx)
  show d.range.relIndex N.ker ≠ 0
  exact Subgroup.relIndex_ne_zero_of_pow_mem h_fg hn h_pow_mem

end

end Paclib
