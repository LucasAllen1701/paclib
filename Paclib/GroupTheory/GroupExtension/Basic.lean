/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/constantterm/gln (commit 9924a35), Apache 2.0.
-/
import Paclib.GroupTheory.GroupExtension.Defs
import Paclib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Herbrand quotients in short exact sequences

Two homomorphisms `d : M →* M'` and `e : M' →* M` with `e.range ≤ d.ker` and `d.range ≤ e.ker` have a Herbrand quotient, the quotient of
`e.range.relIndex d.ker` and `d.range.relIndex e.ker` (`Paclib.GroupTheory.Index`). Here are two short exact sequences `S` and `S'`, with
homomorphisms from each group of `S` to the one of `S'` and back that commute with the maps of the sequences.

The lemmas marked "gln" are adapted from the folder `ForMathlib` of constantterm's gln, which is under the Apache 2.0 licence, as paclib is.
`docs/gln.md` says how they were chosen.
-/

namespace Paclib

section
variable {L L' M M' N N' : Type*} [Group L] [Group L'] [Group M] [Group M'] [Group N] [Group N']
  {a : L →* L'} {a' : L' →* L} {b : M →* M'} {b' : M' →* M} {c : N →* N'} {c' : N' →* N}

/-- **The Herbrand quotient is multiplicative in short exact sequences.** The groups need not be commutative, and the equation also holds
if some of the indices are infinite. (gln: `HerbrandQuotient.cardH_mul_of_exact`, for the action of a cyclic group on commutative groups) -/
theorem GroupExtension.relIndex_range_ker_mul (S : GroupExtension L M N) (S' : GroupExtension L' M' N')
    (hab : S'.inl.comp a = b.comp S.inl) (hab' : S.inl.comp a' = b'.comp S'.inl)
    (hbc : S'.rightHom.comp b = c.comp S.rightHom) (hbc' : S.rightHom.comp b' = c'.comp S'.rightHom)
    (h : b'.range ≤ b.ker) (h' : b.range ≤ b'.ker) :
    b'.range.relIndex b.ker * (a.range.relIndex a'.ker * c.range.relIndex c'.ker) =
      b.range.relIndex b'.ker * (a'.range.relIndex a.ker * c'.range.relIndex c.ker) := by
  have h_map : S.inl.range.map b ≤ S'.inl.range := by
    rw [← MonoidHom.range_comp, ← hab, MonoidHom.range_comp]
    exact _root_.Subgroup.map_le_range _ _
  have h_map' : S'.inl.range.map b' ≤ S.inl.range := by
    rw [← MonoidHom.range_comp, ← hab', MonoidHom.range_comp]
    exact _root_.Subgroup.map_le_range _ _
  show b'.range.relIndex b.ker * (a.range.relIndex a'.ker * c.range.relIndex c'.ker) =
    b.range.relIndex b'.ker * (a'.range.relIndex a.ker * c'.range.relIndex c.ker)
  rw [MonoidHom.relIndex_range_ker_of_injective S.inl_injective S'.inl_injective hab hab',
    MonoidHom.relIndex_range_ker_of_injective S'.inl_injective S.inl_injective hab' hab,
    MonoidHom.relIndex_range_ker_of_surjective S.rightHom_surjective S'.rightHom_surjective hbc hbc',
    MonoidHom.relIndex_range_ker_of_surjective S'.rightHom_surjective S.rightHom_surjective hbc' hbc,
    ← S.range_inl_eq_ker_rightHom, ← S'.range_inl_eq_ker_rightHom,
    Subgroup.relIndex_map_mul_relIndex_comap h h_map, Subgroup.relIndex_map_mul_relIndex_comap h' h_map']
  ring

/-- In a short exact sequence, the order of `c.ker` modulo `c'.range` divides the product of the orders for the other two groups, where
the one for the subgroups is that of the other homology group. -/
theorem GroupExtension.relIndex_range_ker_dvd_mul_left (S : GroupExtension L M N) (S' : GroupExtension L' M' N')
    (hab : S'.inl.comp a = b.comp S.inl) (hab' : S.inl.comp a' = b'.comp S'.inl)
    (hbc : S'.rightHom.comp b = c.comp S.rightHom) (hbc' : S.rightHom.comp b' = c'.comp S'.rightHom)
    (h : b'.range ≤ b.ker) (h' : b.range ≤ b'.ker) : c'.range.relIndex c.ker ∣ b'.range.relIndex b.ker * a.range.relIndex a'.ker := by
  have h_map : S.inl.range.map b ≤ S'.inl.range := by
    rw [← MonoidHom.range_comp, ← hab, MonoidHom.range_comp]
    exact _root_.Subgroup.map_le_range _ _
  show c'.range.relIndex c.ker ∣ b'.range.relIndex b.ker * a.range.relIndex a'.ker
  rw [MonoidHom.relIndex_range_ker_of_surjective S.rightHom_surjective S'.rightHom_surjective hbc hbc',
    MonoidHom.relIndex_range_ker_of_injective S'.inl_injective S.inl_injective hab' hab, ← S.range_inl_eq_ker_rightHom,
    ← S'.range_inl_eq_ker_rightHom, Subgroup.relIndex_sup_comap h h_map,
    Subgroup.relIndex_inf_eq_relIndex_inf_mul (_root_.Subgroup.map_le_range _ _) h']
  exact mul_dvd_mul (_root_.Subgroup.relIndex_dvd_of_le_left _ le_sup_left) (dvd_mul_right _ _)

/-- In a short exact sequence, the order of `a.ker` modulo `a'.range` divides the product of the orders for the other two groups, where
the one for the quotients is that of the other homology group. -/
theorem GroupExtension.relIndex_range_ker_dvd_mul_right (S : GroupExtension L M N) (S' : GroupExtension L' M' N')
    (hab : S'.inl.comp a = b.comp S.inl) (hab' : S.inl.comp a' = b'.comp S'.inl)
    (hbc : S'.rightHom.comp b = c.comp S.rightHom) (hbc' : S.rightHom.comp b' = c'.comp S'.rightHom)
    (h : b'.range ≤ b.ker) (h' : b.range ≤ b'.ker) : a'.range.relIndex a.ker ∣ b'.range.relIndex b.ker * c.range.relIndex c'.ker := by
  have h_map : S'.inl.range.map b' ≤ S.inl.range := by
    rw [← MonoidHom.range_comp, ← hab', MonoidHom.range_comp]
    exact _root_.Subgroup.map_le_range _ _
  have h_dvd : b'.range.relIndex (S.inl.range ⊓ b.ker) ∣ b'.range.relIndex b.ker :=
    Dvd.intro _ (Subgroup.relIndex_inf_mul_relIndex_sup h)
  show a'.range.relIndex a.ker ∣ b'.range.relIndex b.ker * c.range.relIndex c'.ker
  rw [MonoidHom.relIndex_range_ker_of_surjective S'.rightHom_surjective S.rightHom_surjective hbc' hbc,
    MonoidHom.relIndex_range_ker_of_injective S.inl_injective S'.inl_injective hab hab', ← S.range_inl_eq_ker_rightHom,
    ← S'.range_inl_eq_ker_rightHom, Subgroup.relIndex_sup_comap h' h_map,
    Subgroup.relIndex_inf_eq_relIndex_inf_mul (_root_.Subgroup.map_le_range _ _) h, mul_comm]
  exact mul_dvd_mul h_dvd (dvd_mul_left _ _)

/-- Dividing by finite subgroups `L` and `L'` changes the Herbrand quotient by the quotient of their orders. -/
theorem GroupExtension.relIndex_range_ker_mul_of_finite_left [Finite L] (S : GroupExtension L M N) (S' : GroupExtension L' M' N')
    (hab : S'.inl.comp a = b.comp S.inl) (hab' : S.inl.comp a' = b'.comp S'.inl)
    (hbc : S'.rightHom.comp b = c.comp S.rightHom) (hbc' : S.rightHom.comp b' = c'.comp S'.rightHom)
    (ha : a'.range ≤ a.ker) (ha' : a.range ≤ a'.ker) (hb : b'.range ≤ b.ker) (hb' : b.range ≤ b'.ker) :
    b'.range.relIndex b.ker * c.range.relIndex c'.ker * Nat.card L' = b.range.relIndex b'.ker * c'.range.relIndex c.ker * Nat.card L := by
  have h_exact := GroupExtension.relIndex_range_ker_mul S S' hab hab' hbc hbc' hb hb'
  have h_card : a'.range.relIndex a.ker * Nat.card L' = a.range.relIndex a'.ker * Nat.card L :=
    MonoidHom.relIndex_range_ker_mul_card ha ha'
  have h_ne_zero : a'.range.relIndex a.ker ≠ 0 := _root_.Subgroup.index_ne_zero_of_finite
  show b'.range.relIndex b.ker * c.range.relIndex c'.ker * Nat.card L' = b.range.relIndex b'.ker * c'.range.relIndex c.ker * Nat.card L
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h_ne_zero) ?_
  linear_combination (b'.range.relIndex b.ker * c.range.relIndex c'.ker) * h_card + Nat.card L * h_exact

/-- Subgroups with finite quotients `N` and `N'` have the same Herbrand quotient, up to the quotient of the orders of `N` and `N'`. -/
theorem GroupExtension.relIndex_range_ker_mul_of_finite_right [Finite N] (S : GroupExtension L M N) (S' : GroupExtension L' M' N')
    (hab : S'.inl.comp a = b.comp S.inl) (hab' : S.inl.comp a' = b'.comp S'.inl)
    (hbc : S'.rightHom.comp b = c.comp S.rightHom) (hbc' : S.rightHom.comp b' = c'.comp S'.rightHom)
    (hb : b'.range ≤ b.ker) (hb' : b.range ≤ b'.ker) (hc : c'.range ≤ c.ker) (hc' : c.range ≤ c'.ker) :
    b'.range.relIndex b.ker * a.range.relIndex a'.ker * Nat.card N' = b.range.relIndex b'.ker * a'.range.relIndex a.ker * Nat.card N := by
  have h_exact := GroupExtension.relIndex_range_ker_mul S S' hab hab' hbc hbc' hb hb'
  have h_card : c'.range.relIndex c.ker * Nat.card N' = c.range.relIndex c'.ker * Nat.card N :=
    MonoidHom.relIndex_range_ker_mul_card hc hc'
  have h_ne_zero : c'.range.relIndex c.ker ≠ 0 := _root_.Subgroup.index_ne_zero_of_finite
  show b'.range.relIndex b.ker * a.range.relIndex a'.ker * Nat.card N' = b.range.relIndex b'.ker * a'.range.relIndex a.ker * Nat.card N
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h_ne_zero) ?_
  linear_combination (b'.range.relIndex b.ker * a.range.relIndex a'.ker) * h_card + Nat.card N * h_exact

/-- Homomorphisms `f` and `f'` with finite kernels and with ranges of finite index change the Herbrand quotient only by the orders of
these kernels and the indices of these ranges, if it is defined for the first two groups. -/
theorem MonoidHom.relIndex_range_ker_mul_of_finite_ker {L L' M M' : Type*} [Group L] [Group L'] [Group M] [Group M']
    {a : L →* L'} {a' : L' →* L} {b : M →* M'} {b' : M' →* M} {f : L →* M} {f' : L' →* M'}
    [f.range.Normal] [f'.range.Normal] [Finite f.ker] [Finite f'.ker] (hf : f.range.index ≠ 0)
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
  have h_left : a'.range.relIndex a.ker * r.range.relIndex r'.ker * Nat.card f'.ker =
      a.range.relIndex a'.ker * r'.range.relIndex r.ker * Nat.card f.ker :=
    GroupExtension.relIndex_range_ker_mul_of_finite_left (a := k) (a' := k') (MonoidHom.toGroupExtension f)
      (MonoidHom.toGroupExtension f') rfl rfl h_r h_r' h_k h_k' ha ha'
  have h_right : b'.range.relIndex b.ker * r.range.relIndex r'.ker * f'.range.index =
      b.range.relIndex b'.ker * r'.range.relIndex r.ker * f.range.index :=
    GroupExtension.relIndex_range_ker_mul_of_finite_right (a := r) (a' := r') (c := q) (c' := q')
      (Subgroup.toGroupExtension f.range) (Subgroup.toGroupExtension f'.range) rfl rfl rfl rfl hb hb' h_q h_q'
  have h_ne_zero : r'.range.relIndex r.ker ≠ 0 :=
    ne_zero_of_dvd_ne_zero (mul_ne_zero h _root_.Subgroup.index_ne_zero_of_finite)
      (GroupExtension.relIndex_range_ker_dvd_mul_left (a := k) (a' := k') (MonoidHom.toGroupExtension f)
        (MonoidHom.toGroupExtension f') rfl rfl h_r h_r' ha ha')
  have h_ne_zero' : r.range.relIndex r'.ker ≠ 0 :=
    ne_zero_of_dvd_ne_zero (mul_ne_zero h' _root_.Subgroup.index_ne_zero_of_finite)
      (GroupExtension.relIndex_range_ker_dvd_mul_left (a := k') (a' := k) (MonoidHom.toGroupExtension f')
        (MonoidHom.toGroupExtension f) rfl rfl h_r' h_r ha' ha)
  show a'.range.relIndex a.ker * b.range.relIndex b'.ker * (Nat.card f'.ker * f.range.index) =
    a.range.relIndex a'.ker * b'.range.relIndex b.ker * (Nat.card f.ker * f'.range.index)
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero h_ne_zero h_ne_zero')) ?_
  linear_combination (b.range.relIndex b'.ker * r'.range.relIndex r.ker * f.range.index) * h_left -
    (a.range.relIndex a'.ker * r'.range.relIndex r.ker * Nat.card f.ker) * h_right

end

/-- A homomorphism with a finite kernel and a range of finite index does not change the Herbrand quotient of two homomorphisms from a group
to itself. (gln: `HerbrandQuotient.cardH_mul_of_finite_ker_of_index_ne_zero`, for the action of a cyclic group on finitely generated
groups) -/
theorem MonoidHom.relIndex_range_ker_mul_relIndex_range {L M : Type*} [Group L] [Group M]
    {a a' : L →* L} {b b' : M →* M} {f : L →* M}
    [f.range.Normal] [Finite f.ker] (hf : f.range.index ≠ 0) (hab : f.comp a = b.comp f) (hab' : f.comp a' = b'.comp f)
    (ha : a'.range ≤ a.ker) (ha' : a.range ≤ a'.ker) (hb : b'.range ≤ b.ker) (hb' : b.range ≤ b'.ker) (h : a'.range.relIndex a.ker ≠ 0)
    (h' : a.range.relIndex a'.ker ≠ 0) :
    a'.range.relIndex a.ker * b.range.relIndex b'.ker = a.range.relIndex a'.ker * b'.range.relIndex b.ker := by
  have h_pos : 0 < Nat.card f.ker * f.range.index := Nat.mul_pos Nat.card_pos (Nat.pos_of_ne_zero hf)
  show a'.range.relIndex a.ker * b.range.relIndex b'.ker = a.range.relIndex a'.ker * b'.range.relIndex b.ker
  exact Nat.eq_of_mul_eq_mul_right h_pos (MonoidHom.relIndex_range_ker_mul_of_finite_ker hf hab hab' ha ha' hb hb' h h')

end Paclib
