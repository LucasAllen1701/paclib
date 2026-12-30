/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.GroupTheory.GroupExtension.Defs

/-!
# Short exact sequences of groups

`GroupExtension N E G` is Mathlib's structure for a short exact sequence `1 → N → E → G → 1`, with the homomorphisms `inl` and `rightHom`.
Here are the two that come up most: that of a homomorphism and that of a normal subgroup.
-/

namespace Paclib

/-- The short exact sequence of a homomorphism `f`: its kernel, its domain and its range. -/
def MonoidHom.toGroupExtension {G H : Type*} [Group G] [Group H] (f : G →* H) : GroupExtension f.ker G f.range where
  inl := f.ker.subtype
  rightHom := f.rangeRestrict
  inl_injective := f.ker.subtype_injective
  range_inl_eq_ker_rightHom := by rw [_root_.Subgroup.range_subtype, MonoidHom.ker_rangeRestrict]
  rightHom_surjective := f.rangeRestrict_surjective

/-- The short exact sequence of a normal subgroup `N` of `G`: `N`, `G` and the quotient. -/
def Subgroup.toGroupExtension {G : Type*} [Group G] (N : Subgroup G) [N.Normal] : GroupExtension N G (G ⧸ N) where
  inl := N.subtype
  rightHom := QuotientGroup.mk' N
  inl_injective := N.subtype_injective
  range_inl_eq_ker_rightHom := by rw [_root_.Subgroup.range_subtype, QuotientGroup.ker_mk']
  rightHom_surjective := QuotientGroup.mk'_surjective N

end Paclib
