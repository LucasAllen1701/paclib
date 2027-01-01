import Paclib.GroupTheory.GroupExtension.Basic

/-!
# A proof whose second half is its first half

The proof of `Paclib.MonoidHom.relIndex_range_ker_mul_of_finite_ker` proves most of its facts twice: once as they are, and once with `L` and `L'`, `M` and `M'`, `a` and `a'`,
`b` and `b'`, `f` and `f'` swapped. `#repeats` finds this (docs/repeats.md). Here is the proof with one definition and five lemmas for these facts, each used at least twice.
The swap goes between groups in different universes, so a `have` for all groups inside the proof would not do. They have to be lemmas of their own.
-/

namespace Paclib.WithinProof
open Paclib

section
variable {G H : Type*} [Group G] [Group H]

/-- A homomorphism restricted to a subgroup and to one that contains the image of it. For submonoids Mathlib has `MonoidHom.restrict`. -/
def restrictSubgroup (φ : G →* H) {S : Subgroup G} {T : Subgroup H} (h : S ≤ T.comap φ) : S →* T :=
  φ.restrict (M' := S.toSubmonoid) (N' := T.toSubmonoid) h

/-- `h_k` and `h_k'`. -/
theorem range_restrictSubgroup_le_ker {φ : G →* H} {ψ : H →* G} {S : Subgroup G} {T : Subgroup H} (hφ : S ≤ T.comap φ)
    (hψ : T ≤ S.comap ψ) (h : ψ.range ≤ φ.ker) : (restrictSubgroup ψ hψ).range ≤ (restrictSubgroup φ hφ).ker :=
  (MonoidHom.range_le_ker_iff _ _).2 (MonoidHom.ext fun x => Subtype.ext (h ⟨x, rfl⟩))

/-- `h_q` and `h_q'`. -/
theorem range_quotientMap_le_ker {φ : G →* H} {ψ : H →* G} {S : Subgroup G} {T : Subgroup H} [S.Normal] [T.Normal] (hφ : S ≤ T.comap φ)
    (hψ : T ≤ S.comap ψ) (h : ψ.range ≤ φ.ker) : (QuotientGroup.map T S ψ hψ).range ≤ (QuotientGroup.map S T φ hφ).ker :=
  (MonoidHom.range_le_ker_iff _ _).2 (QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => congrArg (QuotientGroup.mk (s := T)) (h ⟨x, rfl⟩)))
end

section
variable {L L' M M' : Type*} [Group L] [Group L'] [Group M] [Group M'] {a : L →* L'} {a' : L' →* L} {b : M →* M'} {b' : M' →* M}
  {f : L →* M} {f' : L' →* M'}

/-- `h_ker` and `h_ker'`. -/
theorem ker_le_comap_ker (hab : f'.comp a = b.comp f) : f.ker ≤ f'.ker.comap a := by
  intro x hx
  rw [Subgroup.mem_comap, MonoidHom.mem_ker, ← MonoidHom.comp_apply, hab, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hx, map_one]

/-- `h_range` and `h_range'`. -/
theorem range_le_comap_range (hab : f'.comp a = b.comp f) : f.range ≤ f'.range.comap b := by
  rintro _ ⟨x, rfl⟩
  exact ⟨a x, DFunLike.congr_fun hab x⟩

/-- `h_ne_zero` and `h_ne_zero'`. -/
theorem relIndex_range_ker_restrictSubgroup_ne_zero [Finite f.ker] [Finite f'.ker] (hab : f'.comp a = b.comp f) (hab' : f.comp a' = b'.comp f')
    (ha : a'.range ≤ a.ker) (ha' : a.range ≤ a'.ker) (h : a'.range.relIndex a.ker ≠ 0) :
    (restrictSubgroup b' (range_le_comap_range hab')).range.relIndex (restrictSubgroup b (range_le_comap_range hab)).ker ≠ 0 :=
  ne_zero_of_dvd_ne_zero (mul_ne_zero h Subgroup.index_ne_zero_of_finite)
    (GroupExtension.relIndex_range_ker_dvd_mul_left (a := restrictSubgroup a (ker_le_comap_ker hab)) (a' := restrictSubgroup a' (ker_le_comap_ker hab'))
      (MonoidHom.toGroupExtension f) (MonoidHom.toGroupExtension f') rfl rfl (MonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun hab x))
      (MonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun hab' x)) ha ha')

/-- The theorem of paclib, from the lemmas. -/
theorem relIndex_range_ker_mul_of_finite_ker
    [f.range.Normal] [f'.range.Normal] [Finite f.ker] [Finite f'.ker] (hf : f.range.index ≠ 0)
    (hab : f'.comp a = b.comp f) (hab' : f.comp a' = b'.comp f') (ha : a'.range ≤ a.ker) (ha' : a.range ≤ a'.ker)
    (hb : b'.range ≤ b.ker) (hb' : b.range ≤ b'.ker) (h : a'.range.relIndex a.ker ≠ 0) (h' : a.range.relIndex a'.ker ≠ 0) :
    a'.range.relIndex a.ker * b.range.relIndex b'.ker * (Nat.card f'.ker * f.range.index) =
      a.range.relIndex a'.ker * b'.range.relIndex b.ker * (Nat.card f.ker * f'.range.index) := by
  have h_finite : Finite (M ⧸ f.range) := Nat.finite_of_card_ne_zero hf
  have h_ker := ker_le_comap_ker hab
  have h_ker' := ker_le_comap_ker hab'
  have h_range := range_le_comap_range hab
  have h_range' := range_le_comap_range hab'
  let r := restrictSubgroup b h_range
  let r' := restrictSubgroup b' h_range'
  have h_left : a'.range.relIndex a.ker * r.range.relIndex r'.ker * Nat.card f'.ker =
      a.range.relIndex a'.ker * r'.range.relIndex r.ker * Nat.card f.ker :=
    GroupExtension.relIndex_range_ker_mul_of_finite_left (a := restrictSubgroup a h_ker) (a' := restrictSubgroup a' h_ker')
      (MonoidHom.toGroupExtension f) (MonoidHom.toGroupExtension f') rfl rfl (MonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun hab x))
      (MonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun hab' x)) (range_restrictSubgroup_le_ker h_ker h_ker' ha)
      (range_restrictSubgroup_le_ker h_ker' h_ker ha') ha ha'
  have h_right : b'.range.relIndex b.ker * r.range.relIndex r'.ker * f'.range.index =
      b.range.relIndex b'.ker * r'.range.relIndex r.ker * f.range.index :=
    GroupExtension.relIndex_range_ker_mul_of_finite_right (a := r) (a' := r') (Subgroup.toGroupExtension f.range)
      (Subgroup.toGroupExtension f'.range) rfl rfl rfl rfl hb hb' (range_quotientMap_le_ker h_range h_range' hb)
      (range_quotientMap_le_ker h_range' h_range hb')
  have h_ne_zero : r'.range.relIndex r.ker ≠ 0 := relIndex_range_ker_restrictSubgroup_ne_zero hab hab' ha ha' h
  have h_ne_zero' : r.range.relIndex r'.ker ≠ 0 := relIndex_range_ker_restrictSubgroup_ne_zero hab' hab ha' ha h'
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero h_ne_zero h_ne_zero')) ?_
  linear_combination (b.range.relIndex b'.ker * r'.range.relIndex r.ker * f.range.index) * h_left -
    (a.range.relIndex a'.ker * r'.range.relIndex r.ker * Nat.card f.ker) * h_right

end

end Paclib.WithinProof
