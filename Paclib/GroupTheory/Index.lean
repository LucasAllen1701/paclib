/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.

Adapted from https://github.com/constantterm/gln (commit 9924a35), Apache 2.0.
-/
import Paclib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.Index
import Paclib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.GroupTheory.Index`.

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.

## From CFSG

The lemmas marked "CFSG" are adapted from AxiomMath's formalization of the classification of finite simple groups, which is under the
Apache 2.0 licence, as paclib is. `docs/cfsg.md` says how they were chosen.

## From gln

The lemmas marked "gln" are adapted from the folder `ForMathlib` of constantterm's gln, which is under the Apache 2.0 licence, as paclib is.
`docs/gln.md` says how they were chosen.

### Herbrand quotients

Two homomorphisms `d : M →* M'` and `e : M' →* M` between commutative groups with `e.range ≤ d.ker` and `d.range ≤ e.ker` have two
"homology groups", `d.ker` modulo `e.range` and `e.ker` modulo `d.range`. The Herbrand quotient is the quotient of their orders,
`e.range.relIndex d.ker` and `d.range.relIndex e.ker`. gln has it for the two homomorphisms that belong to the action of a cyclic group
(`Paclib.GroupTheory.FiniteAbelian.Basic`), with definitions for the two orders. Here the statements are products of indices, so they need
no definition, and most of them hold for infinite indices too, which count as `0`. For `e = 1` they are about the order of the kernel and
the index of the range of `d`.
-/

namespace Paclib

open _root_.Equiv _root_.MulAction
variable {A X : Type*} [Group A] [MulAction A X]

/-- The index of a stabilizer is at most the number of possible images. (crypto-notes:
`PermGroups.relIndex_stabilizer_le`) -/
theorem relIndex_stabilizer_le_card {G : Subgroup A} {Γ : Finset X} {p : X} (b : A) (h : ∀ g ∈ G, (b * g) • p ∈ Γ) :
    (stabilizer A p).relIndex G ≤ Γ.card := by
  have h_mk_mul_smul_injective (rep : G ⧸ (stabilizer A p).subgroupOf G → G) (spec : ∀ c, QuotientGroup.mk (rep c) = c) :
      Function.Injective fun c => (⟨_, h _ (rep c).2⟩ : {q // q ∈ Γ}) := by
    intro c d eq
    rw [← spec c, ← spec d]
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (inv_mul_mem_stabilizer_iff.2
      (MulAction.injective b (by simpa only [mul_smul] using congrArg Subtype.val eq.symm))))
  show (stabilizer A p).relIndex G ≤ Γ.card
  choose rep spec using QuotientGroup.mk_surjective (s := (stabilizer A p).subgroupOf G)
  exact (Nat.card_le_card_of_injective _ (h_mk_mul_smul_injective rep spec)).trans (Nat.card_eq_finsetCard Γ).le

open _root_.Subgroup in
/-- The index of `H ∩ K` in `K` is at most the index of `H`, if that is finite. (abc-lean:
`Subgroup.relIndex_le_index`) -/
theorem Subgroup.relIndex_le_index {G : Type*} [Group G] {H K : Subgroup G} [H.FiniteIndex] :
    H.relIndex K ≤ H.index :=
  (relIndex_le_of_le_right le_top (by simpa using index_ne_zero)).trans_eq (relIndex_top_right H)

section
variable {G : Type*} [Group G]

open scoped _root_.Pointwise in
/-- `H` has the same index in `H ⊔ K` as in `K`, if every element of `H ⊔ K` is a product of one of `K` and one of `H`. -/
theorem Subgroup.relIndex_sup_of_coe_sup_eq_mul {H K : Subgroup G} (h : ((H ⊔ K : Subgroup G) : Set G) = (K : Set G) * H) :
    H.relIndex (H ⊔ K) = H.relIndex K := by
  have h_mk (x : (H ⊔ K : Subgroup G)) (k : G) (hk : k ∈ K) (a : G) (ha : a ∈ H) (hx : k * a = x) :
      Subgroup.quotientSubgroupOfEmbeddingOfLE H (le_sup_right : K ≤ H ⊔ K) (QuotientGroup.mk ⟨k, hk⟩) = QuotientGroup.mk x := by
    rw [_root_.Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk, QuotientGroup.eq, _root_.Subgroup.mem_subgroupOf]
    simpa [← hx] using ha
  have h_exists (x : (H ⊔ K : Subgroup G)) : ∃ k ∈ (K : Set G), ∃ a ∈ (H : Set G), k * a = x := Set.mem_mul.1 (h ▸ x.2)
  have h_surjective : Function.Surjective (Subgroup.quotientSubgroupOfEmbeddingOfLE H (le_sup_right : K ≤ H ⊔ K)) := by
    rintro ⟨x⟩
    obtain ⟨k, hk, a, ha, hx⟩ := h_exists x
    exact ⟨_, h_mk x k hk a ha hx⟩
  show H.relIndex (H ⊔ K) = H.relIndex K
  exact (Nat.card_eq_of_bijective _ ⟨Function.Embedding.injective _, h_surjective⟩).symm

/-- Mathlib's `Subgroup.relIndex_sup_right` is the case of a normal subgroup `H`. -/
theorem Subgroup.relIndex_sup_of_le_normalizer {H K : Subgroup G} (h : K ≤ Subgroup.normalizer (H : Set G)) :
    H.relIndex (H ⊔ K) = H.relIndex K :=
  Subgroup.relIndex_sup_of_coe_sup_eq_mul (by rw [sup_comm, _root_.Subgroup.coe_mul_of_left_le_normalizer_right K H h])

/-- The same if it is `H` that normalizes `K`. -/
theorem Subgroup.relIndex_sup_of_le_normalizer' {H K : Subgroup G} (h : H ≤ Subgroup.normalizer (K : Set G)) :
    H.relIndex (H ⊔ K) = H.relIndex K :=
  Subgroup.relIndex_sup_of_coe_sup_eq_mul (by rw [sup_comm, _root_.Subgroup.coe_mul_of_right_le_normalizer_left K H h])

/-- (CFSG: `GroupTheory.WielandtProduct.index_dvd_card_of_sup_eq_top`, for a finite group) -/
theorem Subgroup.index_dvd_card_of_sup_eq_top {H K : Subgroup G} [K.Normal] (h : H ⊔ K = ⊤) : H.index ∣ Nat.card K := by
  have h_index : H.index = H.relIndex K := by
    rw [← Subgroup.relIndex_sup_of_le_normalizer' _root_.Subgroup.le_normalizer_of_normal, h, _root_.Subgroup.relIndex_top_right]
  show H.index ∣ Nat.card K
  exact h_index ▸ _root_.Subgroup.relIndex_dvd_card H K

/-- A subgroup whose order is prime to the index of a normal subgroup `K` lies in `K`. (CFSG:
`GroupTheory.WielandtProduct.le_of_coprime_index`, for a finite group) -/
theorem Subgroup.le_of_coprime_card_index {K H : Subgroup G} [K.Normal] (h : (Nat.card H).Coprime K.index) : H ≤ K := by
  have h_dvd_card : Nat.card (H.map (QuotientGroup.mk' K)) ∣ Nat.card H := _root_.Subgroup.card_map_dvd _ _
  have h_dvd_index : Nat.card (H.map (QuotientGroup.mk' K)) ∣ K.index := _root_.Subgroup.card_subgroup_dvd_card _
  have h_card : Nat.card (H.map (QuotientGroup.mk' K)) = 1 := Nat.eq_one_of_dvd_coprimes h h_dvd_card h_dvd_index
  show H ≤ K
  rwa [_root_.Subgroup.card_eq_one, _root_.Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h_card

/-- If `C` normalizes `K`, then a subgroup of `K ⊔ C` whose order is prime to that of `C` lies in `K`. (CFSG:
`GroupTheory.le_of_le_sup_of_isPGroup_of_not_dvd_card`, for a `p`-subgroup of a finite group) -/
theorem Subgroup.le_of_le_sup_of_coprime {K C Q : Subgroup G} (hC : C ≤ Subgroup.normalizer (K : Set G)) (hQ : Q ≤ K ⊔ C)
    (h : (Nat.card Q).Coprime (Nat.card C)) : Q ≤ K := by
  have h_normal : (K.subgroupOf (K ⊔ C)).Normal :=
    _root_.Subgroup.normal_subgroupOf_of_le_normalizer (sup_le _root_.Subgroup.le_normalizer hC)
  have h_index : (K.subgroupOf (K ⊔ C)).index = K.relIndex C := Subgroup.relIndex_sup_of_le_normalizer hC
  have h_card : Nat.card (Q.subgroupOf (K ⊔ C)) = Nat.card Q := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ).toEquiv
  have h_coprime : (Nat.card (Q.subgroupOf (K ⊔ C))).Coprime (K.subgroupOf (K ⊔ C)).index := by
    rw [h_index, h_card]
    exact h.coprime_dvd_right (_root_.Subgroup.relIndex_dvd_card K C)
  have h_le : Q.subgroupOf (K ⊔ C) ≤ K.subgroupOf (K ⊔ C) := Subgroup.le_of_coprime_card_index h_coprime
  show Q ≤ K
  exact fun x hx => h_le (x := ⟨x, hQ hx⟩) hx

end

section
variable {G H : Type*} [Group G] [Group H]

/-- The index of `K` in `L`, computed on the kernel and on the range of a homomorphism. (gln:
`GroupIndex.index_eq_relIndex_ker_mul_relIndex_range`, for `L = ⊤` and commutative groups) -/
theorem Subgroup.relIndex_eq_relIndex_inf_ker_mul (f : G →* H) {K L : Subgroup G} (h : K ≤ L) :
    K.relIndex L = K.relIndex (L ⊓ f.ker) * (K.map f).relIndex (L.map f) := by
  have h_normalizer : K ≤ Subgroup.normalizer ((L ⊓ f.ker : Subgroup G) : Set G) :=
    (le_inf h le_top).trans ((inf_le_inf _root_.Subgroup.le_normalizer (_root_.Subgroup.normalizer_eq_top f.ker).ge).trans
      _root_.Subgroup.inf_normalizer_le_normalizer_inf)
  have h_inf_le : (K ⊔ f.ker) ⊓ L ≤ K ⊔ L ⊓ f.ker := by
    rintro x ⟨hx, hxL⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := _root_.Subgroup.mem_sup_of_normal_right.1 hx
    exact _root_.Subgroup.mul_mem_sup hy ⟨(_root_.Subgroup.mul_mem_cancel_left L (h hy)).1 hxL, hz⟩
  have h_inf : (K ⊔ f.ker) ⊓ L = K ⊔ L ⊓ f.ker :=
    le_antisymm h_inf_le (le_inf (sup_le_sup_left inf_le_right K) (sup_le h inf_le_left))
  have h_relIndex_map : (K.map f).relIndex (L.map f) = (K ⊔ L ⊓ f.ker).relIndex L := by
    rw [← _root_.Subgroup.relIndex_comap, _root_.Subgroup.comap_map_eq, ← _root_.Subgroup.inf_relIndex_right, h_inf]
  show K.relIndex L = K.relIndex (L ⊓ f.ker) * (K.map f).relIndex (L.map f)
  rw [h_relIndex_map, ← Subgroup.relIndex_sup_of_le_normalizer' h_normalizer,
    _root_.Subgroup.relIndex_mul_relIndex _ _ _ le_sup_left (sup_le h inf_le_left)]

/-- If `K` lies between `H` and `L`, and its index in `L` is finite and not smaller than that of `H`, then `K = H`. (gln:
`GroupIndex.le_of_relIndex_le_relIndex`) -/
theorem Subgroup.le_of_relIndex_le_relIndex {H K L : Subgroup G} (hHK : H ≤ K) (hKL : K ≤ L) (h0 : H.relIndex L ≠ 0)
    (h : H.relIndex L ≤ K.relIndex L) : K ≤ H := by
  have h_mul : H.relIndex K * K.relIndex L = H.relIndex L := _root_.Subgroup.relIndex_mul_relIndex H K L hHK hKL
  have h_pos : 0 < K.relIndex L := Nat.pos_of_ne_zero (right_ne_zero_of_mul (h_mul.trans_ne h0))
  have h_le_one : H.relIndex K ≤ 1 := Nat.le_of_mul_le_mul_right (by rwa [h_mul, one_mul]) h_pos
  have h_ne_zero : H.relIndex K ≠ 0 := left_ne_zero_of_mul (h_mul.trans_ne h0)
  show K ≤ H
  exact _root_.Subgroup.relIndex_eq_one.1 (le_antisymm h_le_one (Nat.pos_of_ne_zero h_ne_zero))

/-- Mathlib's `Subgroup.index_prod` is the case `L = ⊤`, `L' = ⊤`. (gln: `GroupIndex.relIndex_prod_prod`, for commutative groups) -/
theorem Subgroup.relIndex_prod_prod (K L : Subgroup G) (K' L' : Subgroup H) :
    (K.prod K').relIndex (L.prod L') = K.relIndex L * K'.relIndex L' := by
  have h_subgroupOf : (K.prod K').subgroupOf (L.prod L') =
      ((K.subgroupOf L).prod (K'.subgroupOf L')).comap (L.prodEquiv L' : L.prod L' →* L × L') := rfl
  show (K.prod K').relIndex (L.prod L') = K.relIndex L * K'.relIndex L'
  rw [_root_.Subgroup.relIndex, h_subgroupOf, _root_.Subgroup.index_comap_of_surjective _ (L.prodEquiv L').surjective,
    _root_.Subgroup.index_prod, _root_.Subgroup.relIndex, _root_.Subgroup.relIndex]

/-- If a homomorphism `f` from a group to itself maps a subgroup `K` of finite index that contains its kernel into `K`, then the image of
`K` has the same index in `K` as the range of `f` in the group. (gln: `GroupIndex.powIndex_subgroup`, for the `n`-th power in a
commutative group without `n`-torsion) -/
theorem Subgroup.relIndex_map_eq_index_range {f : G →* G} {K : Subgroup G} (hK : f.ker ≤ K) (h : K.map f ≤ K) (h0 : K.index ≠ 0) :
    (K.map f).relIndex K = f.range.index := by
  have h_mul : (K.map f).relIndex K * K.index = f.range.index * K.index := by
    rw [_root_.Subgroup.relIndex_mul_index h, _root_.Subgroup.index_map, sup_eq_left.2 hK, mul_comm]
  show (K.map f).relIndex K = f.range.index
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h0) h_mul

/-- In a homomorphism `a, b, c` between two short exact sequences with `c` injective, the index of the range of `b` is the product of the
indices of the ranges of `a` and `c`. (gln: `GroupIndex.powIndex_eq_ker_mul`, for the `n`-th power in commutative groups) -/
theorem MonoidHom.index_range_of_exact {L L' M M' N N' : Type*} [Group L] [Group L'] [Group M] [Group M'] [Group N] [Group N']
    {f : L →* M} {g : M →* N} {f' : L' →* M'} {g' : M' →* N'} {a : L →* L'} {b : M →* M'} {c : N →* N'}
    (hf' : Function.Injective f') (hg : Function.Surjective g) (hg' : Function.Surjective g') (hfg : f.range = g.ker)
    (hfg' : f'.range = g'.ker) (hab : f'.comp a = b.comp f) (hbc : g'.comp b = c.comp g) (hc : Function.Injective c) :
    b.range.index = a.range.index * c.range.index := by
  have h_map : b.range.map g' = c.range := by
    rw [← MonoidHom.range_comp, hbc, MonoidHom.range_comp, MonoidHom.range_eq_top.2 hg, ← MonoidHom.range_eq_map]
  have h_ker : g'.ker.comap b = f.range := by rw [MonoidHom.comap_ker, hbc, MonoidHom.ker_comp_of_injective _ _ hc, hfg]
  have h_inf : b.range ⊓ g'.ker = a.range.map f' := by
    rw [← _root_.Subgroup.map_comap_eq, h_ker, ← MonoidHom.range_comp, ← MonoidHom.range_comp, hab]
  have h_relIndex : b.range.relIndex g'.ker = a.range.index := by
    rw [← _root_.Subgroup.inf_relIndex_right, h_inf, ← hfg', MonoidHom.range_eq_map f',
      _root_.Subgroup.relIndex_map_map_of_injective _ _ hf', _root_.Subgroup.relIndex_top_right]
  show b.range.index = a.range.index * c.range.index
  rw [← _root_.Subgroup.relIndex_top_right, Subgroup.relIndex_eq_relIndex_inf_ker_mul g' le_top, top_inf_eq, h_relIndex, h_map,
    ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 hg', _root_.Subgroup.relIndex_top_right]

end

section Herbrand

section
variable {M M' : Type*} [CommGroup M] [Group M'] {d : M →* M'} {e : M' →* M}

/-- (gln: a step of `HerbrandQuotient.relIndex_map_mul_relIndex_comap`) -/
theorem Subgroup.relIndex_range_sup_comap {K : Subgroup M} {K' : Subgroup M'} (h : e.range ≤ d.ker) (hd : K.map d ≤ K') :
    (e.range ⊔ K).relIndex (K'.comap d) = (e.range ⊔ K ⊓ d.ker).relIndex d.ker * (K.map d).relIndex (d.range ⊓ K') := by
  have h_ker_le : d.ker ≤ K'.comap d := _root_.Subgroup.ker_le_comap d K'
  have h_sup : K ⊔ d.ker = e.range ⊔ K ⊔ d.ker := by rw [sup_right_comm, sup_eq_right.2 h, sup_comm]
  have h_map : (K.map d).relIndex (d.range ⊓ K') = (e.range ⊔ K ⊔ d.ker).relIndex (K'.comap d) := by
    rw [← _root_.Subgroup.map_comap_eq, _root_.Subgroup.relIndex_map_map, sup_eq_left.2 h_ker_le, h_sup]
  have h_ker : (e.range ⊔ K ⊓ d.ker).relIndex d.ker = (e.range ⊔ K).relIndex (e.range ⊔ K ⊔ d.ker) := by
    rw [← sup_inf_assoc_of_le K h, _root_.Subgroup.inf_relIndex_right, sup_comm _ d.ker, _root_.Subgroup.relIndex_sup_right]
  have h_le : e.range ⊔ K ⊔ d.ker ≤ K'.comap d :=
    sup_le (sup_le (h.trans h_ker_le) (_root_.Subgroup.map_le_iff_le_comap.1 hd)) h_ker_le
  show (e.range ⊔ K).relIndex (K'.comap d) = (e.range ⊔ K ⊓ d.ker).relIndex d.ker * (K.map d).relIndex (d.range ⊓ K')
  rw [h_map, h_ker, _root_.Subgroup.relIndex_mul_relIndex _ _ _ le_sup_left h_le]

/-- (gln: a step of `HerbrandQuotient.relIndex_map_mul_relIndex_comap`) -/
theorem Subgroup.relIndex_map_inf_ker {M M' : Type*} [Group M] [Group M'] {d : M →* M'} {e : M' →* M}
    {K : Subgroup M} {K' : Subgroup M'} (h : e.range ≤ d.ker) (he : K'.map e ≤ K) :
    (K'.map e).relIndex (K ⊓ d.ker) = (K'.map e).relIndex (e.range ⊓ K) * e.range.relIndex (K ⊓ d.ker) := by
  have h_inf : e.range ⊓ (K ⊓ d.ker) = e.range ⊓ K := by rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans h)]
  have h_le : K'.map e ≤ e.range ⊓ K := le_inf (_root_.Subgroup.map_le_range _ _) he
  show (K'.map e).relIndex (K ⊓ d.ker) = (K'.map e).relIndex (e.range ⊓ K) * e.range.relIndex (K ⊓ d.ker)
  rw [← _root_.Subgroup.inf_relIndex_right e.range, h_inf,
    _root_.Subgroup.relIndex_mul_relIndex _ _ _ h_le (le_inf inf_le_right (inf_le_left.trans h))]

/-- The first factor is the order of `d.ker` modulo `e.range` for the subgroups `K` and `K'`, and the second is that for the quotients by
them. (gln: `HerbrandQuotient.relIndex_map_mul_relIndex_comap`, for `M = M'` and `K = K'`) -/
theorem Subgroup.relIndex_map_mul_relIndex_comap {K : Subgroup M} {K' : Subgroup M'} (h : e.range ≤ d.ker) (hd : K.map d ≤ K')
    (he : K'.map e ≤ K) :
    (K'.map e).relIndex (K ⊓ d.ker) * (e.range ⊔ K).relIndex (K'.comap d) =
      e.range.relIndex d.ker * ((K'.map e).relIndex (e.range ⊓ K) * (K.map d).relIndex (d.range ⊓ K')) := by
  have h_ker : e.range.relIndex d.ker = e.range.relIndex (K ⊓ d.ker) * (e.range ⊔ K ⊓ d.ker).relIndex d.ker := by
    rw [← _root_.Subgroup.relIndex_sup_left (K := e.range) (H := K ⊓ d.ker),
      _root_.Subgroup.relIndex_mul_relIndex _ _ _ le_sup_left (sup_le h inf_le_right)]
  show (K'.map e).relIndex (K ⊓ d.ker) * (e.range ⊔ K).relIndex (K'.comap d) =
    e.range.relIndex d.ker * ((K'.map e).relIndex (e.range ⊓ K) * (K.map d).relIndex (d.range ⊓ K'))
  rw [Subgroup.relIndex_range_sup_comap h hd, Subgroup.relIndex_map_inf_ker h he, h_ker]
  ring

/-- The Herbrand quotient of two finite groups `M` and `M'` is the quotient of their orders. For `M = M'` it is `1`. (gln:
`HerbrandQuotient.cardH0_eq_cardH1_of_finite`, for `M = M'`) -/
theorem MonoidHom.relIndex_range_ker_mul_card {M M' : Type*} [Group M] [Group M'] {d : M →* M'} {e : M' →* M}
    (h : e.range ≤ d.ker) (h' : d.range ≤ e.ker) :
    e.range.relIndex d.ker * Nat.card M' = d.range.relIndex e.ker * Nat.card M := by
  have h_card : e.range.relIndex d.ker * Nat.card e.range = Nat.card d.ker := by
    simpa [inf_eq_left.2 h] using _root_.Subgroup.relIndex_mul_card e.range d.ker
  have h_card' : d.range.relIndex e.ker * Nat.card d.range = Nat.card e.ker := by
    simpa [inf_eq_left.2 h'] using _root_.Subgroup.relIndex_mul_card d.range e.ker
  show e.range.relIndex d.ker * Nat.card M' = d.range.relIndex e.ker * Nat.card M
  rw [← _root_.Subgroup.card_ker_mul_card_range d, ← _root_.Subgroup.card_ker_mul_card_range e, ← h_card, ← h_card']
  ring

end

section
variable {L L' M M' N N' : Type*} [CommGroup L] [CommGroup L'] [CommGroup M] [CommGroup M'] [Group N] [Group N']
  {a : L →* L'} {a' : L' →* L} {b : M →* M'} {b' : M' →* M} {c : N →* N'} {c' : N' →* N}
  {f : L →* M} {f' : L' →* M'} {g : M →* N} {g' : M' →* N'}

/-- The order of `a.ker` modulo `a'.range`, computed in a larger group. (gln: a step of `HerbrandQuotient.cardH_mul_of_exact`) -/
theorem MonoidHom.relIndex_range_ker_of_injective {L L' M M' : Type*} [Group L] [Group L'] [Group M] [Group M']
    {a : L →* L'} {a' : L' →* L} {b : M →* M'} {b' : M' →* M} {f : L →* M} {f' : L' →* M'}
    (hf : Function.Injective f) (hf' : Function.Injective f') (h : f'.comp a = b.comp f)
    (h' : f.comp a' = b'.comp f') : a'.range.relIndex a.ker = (f'.range.map b').relIndex (f.range ⊓ b.ker) := by
  rw [← _root_.Subgroup.relIndex_map_map_of_injective _ _ hf, MonoidHom.map_ker_of_comp_eq hf' h, ← MonoidHom.range_comp,
    ← MonoidHom.range_comp, h']

/-- The order of `c.ker` modulo `c'.range`, computed in a group that maps onto it. (gln: a step of
`HerbrandQuotient.cardH_mul_of_exact`) -/
theorem MonoidHom.relIndex_range_ker_of_surjective {M M' N N' : Type*} [Group M] [Group M'] [Group N] [Group N']
    {b : M →* M'} {b' : M' →* M} {c : N →* N'} {c' : N' →* N} {g : M →* N} {g' : M' →* N'}
    (hg : Function.Surjective g) (hg' : Function.Surjective g')
    (h : g'.comp b = c.comp g) (h' : g.comp b' = c'.comp g') :
    c'.range.relIndex c.ker = (b'.range ⊔ g.ker).relIndex (g'.ker.comap b) := by
  rw [← _root_.Subgroup.map_comap_eq_self_of_surjective hg c.ker, ← _root_.Subgroup.relIndex_comap,
    MonoidHom.comap_range_of_comp_eq hg' h', MonoidHom.comap_ker, MonoidHom.comap_ker, h]

/-- **The Herbrand quotient is multiplicative in short exact sequences.** The equation also holds if some of the indices are infinite.
(gln: `HerbrandQuotient.cardH_mul_of_exact`, for the action of a cyclic group) -/
theorem MonoidHom.relIndex_range_ker_mul_of_exact (hf : Function.Injective f) (hf' : Function.Injective f')
    (hg : Function.Surjective g) (hg' : Function.Surjective g') (hfg : f.range = g.ker) (hfg' : f'.range = g'.ker)
    (hab : f'.comp a = b.comp f) (hab' : f.comp a' = b'.comp f') (hbc : g'.comp b = c.comp g) (hbc' : g.comp b' = c'.comp g')
    (h : b'.range ≤ b.ker) (h' : b.range ≤ b'.ker) :
    b'.range.relIndex b.ker * (a.range.relIndex a'.ker * c.range.relIndex c'.ker) =
      b.range.relIndex b'.ker * (a'.range.relIndex a.ker * c'.range.relIndex c.ker) := by
  have h_map : f.range.map b ≤ f'.range := by
    rw [← MonoidHom.range_comp, ← hab, MonoidHom.range_comp]
    exact _root_.Subgroup.map_le_range _ _
  have h_map' : f'.range.map b' ≤ f.range := by
    rw [← MonoidHom.range_comp, ← hab', MonoidHom.range_comp]
    exact _root_.Subgroup.map_le_range _ _
  show b'.range.relIndex b.ker * (a.range.relIndex a'.ker * c.range.relIndex c'.ker) =
    b.range.relIndex b'.ker * (a'.range.relIndex a.ker * c'.range.relIndex c.ker)
  rw [MonoidHom.relIndex_range_ker_of_injective hf hf' hab hab', MonoidHom.relIndex_range_ker_of_injective hf' hf hab' hab,
    MonoidHom.relIndex_range_ker_of_surjective hg hg' hbc hbc', MonoidHom.relIndex_range_ker_of_surjective hg' hg hbc' hbc, ← hfg, ← hfg',
    Subgroup.relIndex_map_mul_relIndex_comap h h_map h_map', Subgroup.relIndex_map_mul_relIndex_comap h' h_map' h_map]
  ring

/-- In a short exact sequence, the order of `b.ker` modulo `b'.range` divides the product of the orders for the two outer groups. -/
theorem MonoidHom.relIndex_range_ker_dvd_mul {L L' M M' N N' : Type*} [Group L] [Group L'] [Group M] [Group M'] [Group N] [Group N']
    {a : L →* L'} {a' : L' →* L} {b : M →* M'} {b' : M' →* M} {c : N →* N'} {c' : N' →* N}
    {f : L →* M} {f' : L' →* M'} {g : M →* N} {g' : M' →* N'}
    (hf : Function.Injective f) (hf' : Function.Injective f') (hg' : Function.Surjective g')
    (hfg : f.range = g.ker) (hab : f'.comp a = b.comp f) (hab' : f.comp a' = b'.comp f') (hbc : g'.comp b = c.comp g)
    (hbc' : g.comp b' = c'.comp g') (h : b'.range ≤ b.ker) :
    b'.range.relIndex b.ker ∣ a'.range.relIndex a.ker * c'.range.relIndex c.ker := by
  have h_range : b'.range.map g = c'.range := by
    rw [← MonoidHom.range_comp, hbc', MonoidHom.range_comp, MonoidHom.range_eq_top.2 hg', ← MonoidHom.range_eq_map]
  have h_ker_le : b.ker.map g ≤ c.ker := by
    rw [_root_.Subgroup.map_le_iff_le_comap, MonoidHom.comap_ker, ← hbc, ← MonoidHom.comap_ker]
    exact _root_.Subgroup.ker_le_comap b g'.ker
  have h_dvd : b'.range.relIndex (f.range ⊓ b.ker) ∣ a'.range.relIndex a.ker := by
    rw [MonoidHom.relIndex_range_ker_of_injective hf hf' hab hab']
    exact _root_.Subgroup.relIndex_dvd_of_le_left _ (_root_.Subgroup.map_le_range _ _)
  have h_dvd' : c'.range.relIndex (b.ker.map g) ∣ c'.range.relIndex c.ker :=
    Dvd.intro _ (_root_.Subgroup.relIndex_mul_relIndex _ _ _ (h_range ▸ _root_.Subgroup.map_mono h) h_ker_le)
  show b'.range.relIndex b.ker ∣ a'.range.relIndex a.ker * c'.range.relIndex c.ker
  rw [Subgroup.relIndex_eq_relIndex_inf_ker_mul g h, h_range, ← hfg, inf_comm]
  exact mul_dvd_mul h_dvd h_dvd'

/-- In a short exact sequence, the order of `c.ker` modulo `c'.range` divides the product of the orders for the other two groups, where
the one for the subgroups is that of the other homology group. -/
theorem MonoidHom.relIndex_range_ker_dvd_mul_left (hf : Function.Injective f) (hf' : Function.Injective f') (hg : Function.Surjective g)
    (hg' : Function.Surjective g') (hfg : f.range = g.ker) (hfg' : f'.range = g'.ker) (hab : f'.comp a = b.comp f)
    (hab' : f.comp a' = b'.comp f') (hbc : g'.comp b = c.comp g) (hbc' : g.comp b' = c'.comp g') (h : b'.range ≤ b.ker)
    (h' : b.range ≤ b'.ker) : c'.range.relIndex c.ker ∣ b'.range.relIndex b.ker * a.range.relIndex a'.ker := by
  have h_map : f.range.map b ≤ f'.range := by
    rw [← MonoidHom.range_comp, ← hab, MonoidHom.range_comp]
    exact _root_.Subgroup.map_le_range _ _
  show c'.range.relIndex c.ker ∣ b'.range.relIndex b.ker * a.range.relIndex a'.ker
  rw [MonoidHom.relIndex_range_ker_of_surjective hg hg' hbc hbc', MonoidHom.relIndex_range_ker_of_injective hf' hf hab' hab,
    ← hfg, ← hfg', Subgroup.relIndex_range_sup_comap h h_map, Subgroup.relIndex_map_inf_ker h' h_map]
  exact mul_dvd_mul (_root_.Subgroup.relIndex_dvd_of_le_left _ le_sup_left) (dvd_mul_right _ _)

/-- In a short exact sequence, the order of `a.ker` modulo `a'.range` divides the product of the orders for the other two groups, where
the one for the quotients is that of the other homology group. -/
theorem MonoidHom.relIndex_range_ker_dvd_mul_right (hf : Function.Injective f) (hf' : Function.Injective f') (hg : Function.Surjective g)
    (hg' : Function.Surjective g') (hfg : f.range = g.ker) (hfg' : f'.range = g'.ker) (hab : f'.comp a = b.comp f)
    (hab' : f.comp a' = b'.comp f') (hbc : g'.comp b = c.comp g) (hbc' : g.comp b' = c'.comp g') (h : b'.range ≤ b.ker)
    (h' : b.range ≤ b'.ker) : a'.range.relIndex a.ker ∣ b'.range.relIndex b.ker * c.range.relIndex c'.ker := by
  have h_map : f'.range.map b' ≤ f.range := by
    rw [← MonoidHom.range_comp, ← hab', MonoidHom.range_comp]
    exact _root_.Subgroup.map_le_range _ _
  have h_dvd : b'.range.relIndex (f.range ⊓ b.ker) ∣ b'.range.relIndex b.ker := by
    rw [← _root_.Subgroup.relIndex_sup_left (K := b'.range) (H := f.range ⊓ b.ker)]
    exact Dvd.intro _ (_root_.Subgroup.relIndex_mul_relIndex _ _ _ le_sup_left (sup_le h inf_le_right))
  show a'.range.relIndex a.ker ∣ b'.range.relIndex b.ker * c.range.relIndex c'.ker
  rw [MonoidHom.relIndex_range_ker_of_surjective hg' hg hbc' hbc, MonoidHom.relIndex_range_ker_of_injective hf hf' hab hab',
    ← hfg, ← hfg', Subgroup.relIndex_range_sup_comap h' h_map, Subgroup.relIndex_map_inf_ker h h_map, mul_comm]
  exact mul_dvd_mul h_dvd (dvd_mul_left _ _)

/-- Dividing by finite subgroups `L` and `L'` changes the Herbrand quotient by the quotient of their orders. -/
theorem MonoidHom.relIndex_range_ker_mul_of_finite_left [Finite L] (hf : Function.Injective f) (hf' : Function.Injective f')
    (hg : Function.Surjective g) (hg' : Function.Surjective g') (hfg : f.range = g.ker) (hfg' : f'.range = g'.ker)
    (hab : f'.comp a = b.comp f) (hab' : f.comp a' = b'.comp f') (hbc : g'.comp b = c.comp g) (hbc' : g.comp b' = c'.comp g')
    (ha : a'.range ≤ a.ker) (ha' : a.range ≤ a'.ker) (hb : b'.range ≤ b.ker) (hb' : b.range ≤ b'.ker) :
    b'.range.relIndex b.ker * c.range.relIndex c'.ker * Nat.card L' = b.range.relIndex b'.ker * c'.range.relIndex c.ker * Nat.card L := by
  have h_exact := MonoidHom.relIndex_range_ker_mul_of_exact hf hf' hg hg' hfg hfg' hab hab' hbc hbc' hb hb'
  have h_card : a'.range.relIndex a.ker * Nat.card L' = a.range.relIndex a'.ker * Nat.card L :=
    MonoidHom.relIndex_range_ker_mul_card ha ha'
  have h_ne_zero : a'.range.relIndex a.ker ≠ 0 := _root_.Subgroup.index_ne_zero_of_finite
  show b'.range.relIndex b.ker * c.range.relIndex c'.ker * Nat.card L' = b.range.relIndex b'.ker * c'.range.relIndex c.ker * Nat.card L
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h_ne_zero) ?_
  linear_combination (b'.range.relIndex b.ker * c.range.relIndex c'.ker) * h_card + Nat.card L * h_exact

/-- Subgroups with finite quotients `N` and `N'` have the same Herbrand quotient, up to the quotient of the orders of `N` and `N'`. -/
theorem MonoidHom.relIndex_range_ker_mul_of_finite_right [Finite N] (hf : Function.Injective f) (hf' : Function.Injective f')
    (hg : Function.Surjective g) (hg' : Function.Surjective g') (hfg : f.range = g.ker) (hfg' : f'.range = g'.ker)
    (hab : f'.comp a = b.comp f) (hab' : f.comp a' = b'.comp f') (hbc : g'.comp b = c.comp g) (hbc' : g.comp b' = c'.comp g')
    (hb : b'.range ≤ b.ker) (hb' : b.range ≤ b'.ker) (hc : c'.range ≤ c.ker) (hc' : c.range ≤ c'.ker) :
    b'.range.relIndex b.ker * a.range.relIndex a'.ker * Nat.card N' = b.range.relIndex b'.ker * a'.range.relIndex a.ker * Nat.card N := by
  have h_exact := MonoidHom.relIndex_range_ker_mul_of_exact hf hf' hg hg' hfg hfg' hab hab' hbc hbc' hb hb'
  have h_card : c'.range.relIndex c.ker * Nat.card N' = c.range.relIndex c'.ker * Nat.card N :=
    MonoidHom.relIndex_range_ker_mul_card hc hc'
  have h_ne_zero : c'.range.relIndex c.ker ≠ 0 := _root_.Subgroup.index_ne_zero_of_finite
  show b'.range.relIndex b.ker * a.range.relIndex a'.ker * Nat.card N' = b.range.relIndex b'.ker * a'.range.relIndex a.ker * Nat.card N
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h_ne_zero) ?_
  linear_combination (b'.range.relIndex b.ker * a.range.relIndex a'.ker) * h_card + Nat.card N * h_exact

/-- Homomorphisms `f` and `f'` with finite kernels and with ranges of finite index change the Herbrand quotient only by the orders of
these kernels and the indices of these ranges, if it is defined for the first two groups. -/
theorem MonoidHom.relIndex_range_ker_mul_of_finite_ker [Finite f.ker] [Finite f'.ker] (hf : f.range.index ≠ 0)
    (hab : f'.comp a = b.comp f) (hab' : f.comp a' = b'.comp f') (ha : a'.range ≤ a.ker) (ha' : a.range ≤ a'.ker)
    (hb : b'.range ≤ b.ker) (hb' : b.range ≤ b'.ker) (h : a'.range.relIndex a.ker ≠ 0) (h' : a.range.relIndex a'.ker ≠ 0) :
    a'.range.relIndex a.ker * b.range.relIndex b'.ker * (Nat.card f'.ker * f.range.index) =
      a.range.relIndex a'.ker * b'.range.relIndex b.ker * (Nat.card f.ker * f'.range.index) := by
  have h_finite : Finite (M ⧸ f.range) := Nat.finite_of_card_ne_zero hf
  have h_ab (x : L) : f' (a x) = b (f x) := DFunLike.congr_fun hab x
  have h_ab' (x : L') : f (a' x) = b' (f' x) := DFunLike.congr_fun hab' x
  have h_a (x : L') : a (a' x) = 1 := ha ⟨x, rfl⟩
  have h_a' (x : L) : a' (a x) = 1 := ha' ⟨x, rfl⟩
  have h_b (x : M') : b (b' x) = 1 := hb ⟨x, rfl⟩
  have h_b' (x : M) : b' (b x) = 1 := hb' ⟨x, rfl⟩
  have h_ker (x : L) (hx : x ∈ f.ker) : a x ∈ f'.ker := by rw [MonoidHom.mem_ker, h_ab, MonoidHom.mem_ker.1 hx, map_one]
  have h_ker' (x : L') (hx : x ∈ f'.ker) : a' x ∈ f.ker := by rw [MonoidHom.mem_ker, h_ab', MonoidHom.mem_ker.1 hx, map_one]
  have h_range : f.range ≤ f'.range.comap b := by
    rintro _ ⟨x, rfl⟩
    exact ⟨a x, h_ab x⟩
  have h_range' : f'.range ≤ f.range.comap b' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨a' x, h_ab' x⟩
  let k : f.ker →* f'.ker := (a.comp f.ker.subtype).codRestrict f'.ker fun x => h_ker x x.2
  let k' : f'.ker →* f.ker := (a'.comp f'.ker.subtype).codRestrict f.ker fun x => h_ker' x x.2
  let r : f.range →* f'.range := (b.comp f.range.subtype).codRestrict f'.range fun x => h_range x.2
  let r' : f'.range →* f.range := (b'.comp f'.range.subtype).codRestrict f.range fun x => h_range' x.2
  let q : M ⧸ f.range →* M' ⧸ f'.range := QuotientGroup.map _ _ b h_range
  let q' : M' ⧸ f'.range →* M ⧸ f.range := QuotientGroup.map _ _ b' h_range'
  have h_k : k'.range ≤ k.ker := (MonoidHom.range_le_ker_iff _ _).2 (MonoidHom.ext fun x => Subtype.ext (h_a x))
  have h_k' : k.range ≤ k'.ker := (MonoidHom.range_le_ker_iff _ _).2 (MonoidHom.ext fun x => Subtype.ext (h_a' x))
  have h_q : q'.range ≤ q.ker := (MonoidHom.range_le_ker_iff _ _).2 (QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x =>
    congrArg (QuotientGroup.mk (s := f'.range)) (h_b x)))
  have h_q' : q.range ≤ q'.ker := (MonoidHom.range_le_ker_iff _ _).2 (QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x =>
    congrArg (QuotientGroup.mk (s := f.range)) (h_b' x)))
  have h_r : f'.rangeRestrict.comp a = r.comp f.rangeRestrict := MonoidHom.ext fun x => Subtype.ext (h_ab x)
  have h_r' : f.rangeRestrict.comp a' = r'.comp f'.rangeRestrict := MonoidHom.ext fun x => Subtype.ext (h_ab' x)
  have h_exact : f.ker.subtype.range = f.rangeRestrict.ker := by rw [_root_.Subgroup.range_subtype, MonoidHom.ker_rangeRestrict]
  have h_exact' : f'.ker.subtype.range = f'.rangeRestrict.ker := by rw [_root_.Subgroup.range_subtype, MonoidHom.ker_rangeRestrict]
  have h_left : a'.range.relIndex a.ker * r.range.relIndex r'.ker * Nat.card f'.ker =
      a.range.relIndex a'.ker * r'.range.relIndex r.ker * Nat.card f.ker :=
    MonoidHom.relIndex_range_ker_mul_of_finite_left (a := k) (a' := k') f.ker.subtype_injective f'.ker.subtype_injective
      f.rangeRestrict_surjective f'.rangeRestrict_surjective h_exact h_exact' rfl rfl h_r h_r' h_k h_k' ha ha'
  have h_right : b'.range.relIndex b.ker * r.range.relIndex r'.ker * f'.range.index =
      b.range.relIndex b'.ker * r'.range.relIndex r.ker * f.range.index :=
    MonoidHom.relIndex_range_ker_mul_of_finite_right (c := q) (c' := q') f.range.subtype_injective f'.range.subtype_injective
      (QuotientGroup.mk'_surjective _) (QuotientGroup.mk'_surjective _) (by simp) (by simp) rfl rfl rfl rfl hb hb' h_q h_q'
  have h_ne_zero : r'.range.relIndex r.ker ≠ 0 :=
    ne_zero_of_dvd_ne_zero (mul_ne_zero h _root_.Subgroup.index_ne_zero_of_finite)
      (MonoidHom.relIndex_range_ker_dvd_mul_left (a := k) (a' := k') f.ker.subtype_injective f'.ker.subtype_injective
        f.rangeRestrict_surjective f'.rangeRestrict_surjective h_exact h_exact' rfl rfl h_r h_r' ha ha')
  have h_ne_zero' : r.range.relIndex r'.ker ≠ 0 :=
    ne_zero_of_dvd_ne_zero (mul_ne_zero h' _root_.Subgroup.index_ne_zero_of_finite)
      (MonoidHom.relIndex_range_ker_dvd_mul_left (a := k') (a' := k) f'.ker.subtype_injective f.ker.subtype_injective
        f'.rangeRestrict_surjective f.rangeRestrict_surjective h_exact' h_exact rfl rfl h_r' h_r ha' ha)
  show a'.range.relIndex a.ker * b.range.relIndex b'.ker * (Nat.card f'.ker * f.range.index) =
    a.range.relIndex a'.ker * b'.range.relIndex b.ker * (Nat.card f.ker * f'.range.index)
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero h_ne_zero h_ne_zero')) ?_
  linear_combination (b.range.relIndex b'.ker * r'.range.relIndex r.ker * f.range.index) * h_left -
    (a.range.relIndex a'.ker * r'.range.relIndex r.ker * Nat.card f.ker) * h_right

end

/-- A homomorphism with a finite kernel and a range of finite index does not change the Herbrand quotient of two homomorphisms from a group
to itself. (gln: `HerbrandQuotient.cardH_mul_of_finite_ker_of_index_ne_zero`, for the action of a cyclic group on finitely generated
groups) -/
theorem MonoidHom.relIndex_range_ker_mul_relIndex_range {L M : Type*} [CommGroup L] [CommGroup M]
    {a a' : L →* L} {b b' : M →* M} {f : L →* M}
    [Finite f.ker] (hf : f.range.index ≠ 0) (hab : f.comp a = b.comp f) (hab' : f.comp a' = b'.comp f) (ha : a'.range ≤ a.ker)
    (ha' : a.range ≤ a'.ker) (hb : b'.range ≤ b.ker) (hb' : b.range ≤ b'.ker) (h : a'.range.relIndex a.ker ≠ 0)
    (h' : a.range.relIndex a'.ker ≠ 0) :
    a'.range.relIndex a.ker * b.range.relIndex b'.ker = a.range.relIndex a'.ker * b'.range.relIndex b.ker := by
  have h_pos : 0 < Nat.card f.ker * f.range.index := Nat.mul_pos Nat.card_pos (Nat.pos_of_ne_zero hf)
  show a'.range.relIndex a.ker * b.range.relIndex b'.ker = a.range.relIndex a'.ker * b'.range.relIndex b.ker
  exact Nat.eq_of_mul_eq_mul_right h_pos (MonoidHom.relIndex_range_ker_mul_of_finite_ker hf hab hab' ha ha' hb hb' h h')

/-- The Herbrand quotient of a product. (gln: `HerbrandQuotient.cardH_prodMap`, for the action of a cyclic group) -/
theorem MonoidHom.relIndex_range_prodMap_ker_prodMap {L L' M M' : Type*} [Group L] [Group L'] [Group M] [Group M']
    (d : L →* L') (e : L' →* L) (d' : M →* M') (e' : M' →* M) :
    (e.prodMap e').range.relIndex (d.prodMap d').ker = e.range.relIndex d.ker * e'.range.relIndex d'.ker := by
  rw [MonoidHom.range_prodMap, MonoidHom.ker_prodMap, Subgroup.relIndex_prod_prod]

end Herbrand

end Paclib
