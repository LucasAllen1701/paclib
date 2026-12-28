/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Set.Card`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- The multiples of `c` below `n`. (formal-conjectures: `Nat.image_mul_two_Iio`, there for `c = 2`) -/
theorem Nat.image_const_mul_Iio_add_sub_one_div {c : ℕ} (hc : 0 < c) (n : ℕ) :
    (c * ·) '' Set.Iio ((n + c - 1) / c) = {m | c ∣ m} ∩ Set.Iio n := by
  have h_mul_lt_iff (m : ℕ) : m < (n + c - 1) / c ↔ c * m < n := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hc, add_mul, mul_comm m c]; omega
  show (c * ·) '' Set.Iio ((n + c - 1) / c) = {m | c ∣ m} ∩ Set.Iio n
  exact Set.ext fun m => ⟨fun ⟨k, hk, h⟩ => h ▸ ⟨dvd_mul_right c k, (h_mul_lt_iff k).1 hk⟩,
    fun ⟨⟨k, hk⟩, h⟩ => ⟨k, (h_mul_lt_iff k).2 (hk ▸ h), hk.symm⟩⟩

/-- (formal-conjectures: `Nat.ncard_multiples_Iio`) -/
theorem Nat.ncard_setOf_dvd_inter_Iio {c : ℕ} (hc : 0 < c) (n : ℕ) :
    ({m | c ∣ m} ∩ Set.Iio n).ncard = (n + c - 1) / c := by
  rw [← Nat.image_const_mul_Iio_add_sub_one_div hc, Set.ncard_image_of_injective _ (mul_right_injective₀ hc.ne'),
    ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]

open _root_.Set in
/-- Two functions that identify the same points have images of the same size.
(Tau Ceti: `Set.encard_image_eq_encard_image_of_eq_iff`) -/
theorem Set.encard_image_eq_encard_image_of_eq_iff {ι α β : Type*} {f : ι → α} {g : ι → β}
    (h : ∀ i j, f i = f j ↔ g i = g j) (I : Set ι) : (f '' I).encard = (g '' I).encard := by
  have h_of_isEmpty [IsEmpty ι] : (f '' I).encard = (g '' I).encard := by
    simp [Set.eq_empty_of_isEmpty I]
  have hfg : g.FactorsThrough f := fun i j hij => (h i j).mp hij
  have hφ (i₀ : ι) : g = Function.extend f g (fun _ => g i₀) ∘ f := funext fun i => (hfg.extend_apply _ i).symm
  have hij' (i₀ i j : ι) (hij : Function.extend f g (fun x => g i₀) (f i) = Function.extend f g (fun x => g i₀) (f j)) :
      g i = g j := by
    rwa [hfg.extend_apply, hfg.extend_apply] at hij
  show (f '' I).encard = (g '' I).encard
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact h_of_isEmpty
  rw [hφ i₀, Set.image_comp]
  refine (Set.InjOn.encard_image ?_).symm
  rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ hij
  exact (h i j).mpr (hij' i₀ i j hij)

open _root_.Set in
/-- (Tau Ceti: `Set.encard_compl_insert_add_one`) -/
theorem Set.encard_compl_insert_add_one {α : Type*} {s : Set α} {x : α} (hx : x ∉ s) :
    (insert x s)ᶜ.encard + 1 = sᶜ.encard := by
  rw [← encard_sdiff_singleton_add_one (mem_compl hx), insert_eq, compl_union, sdiff_eq,
    inter_comm]

open _root_.Set in
/-- (Tau Ceti: `Set.ncard_preimage_div`) -/
theorem Set.ncard_preimage_div_const (S : Set ℕ) (n : ℕ) : ((· / n) ⁻¹' S).ncard = S.ncard * n := by
  have h_zero : ((· / 0) ⁻¹' S).ncard = S.ncard * 0 := by
    by_cases h0 : 0 ∈ S <;> simp [Set.preimage, h0]
  have h_div (p : ℕ × Fin n) : (n * p.1 + p.2) / n = p.1 := by
    rw [Nat.mul_add_div p.2.pos, Nat.div_eq_of_lt p.2.isLt, add_zero]
  have h_mod (p : ℕ × Fin n) : (n * p.1 + p.2) % n = p.2 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  have h_injective : Function.Injective fun p : ℕ × Fin n => n * p.1 + p.2 := fun p q hpq =>
    Prod.ext ((h_div p).symm.trans ((congrArg (· / n) hpq).trans (h_div q)))
      (Fin.ext ((h_mod p).symm.trans ((congrArg (· % n) hpq).trans (h_mod q))))
  have h_preimage_subset (hn : 0 < n) : (· / n) ⁻¹' S ⊆ (fun p : ℕ × Fin n => n * p.1 + p.2) '' (S ×ˢ univ) := fun i hi =>
    ⟨(i / n, ⟨i % n, Nat.mod_lt _ hn⟩), ⟨hi, mem_univ _⟩, Nat.div_add_mod i n⟩
  have h_subset_preimage : (fun p : ℕ × Fin n => n * p.1 + p.2) '' (S ×ˢ univ) ⊆ (· / n) ⁻¹' S := by
    rintro _ ⟨p, hp, rfl⟩
    exact (congrArg (· ∈ S) (h_div p)).mpr hp.1
  have h_pos (hn : 0 < n) : ((· / n) ⁻¹' S).ncard = S.ncard * n := by
    rw [(h_preimage_subset hn).antisymm h_subset_preimage, ncard_image_of_injective _ h_injective, ncard_prod, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  show ((· / n) ⁻¹' S).ncard = S.ncard * n
  rcases n.eq_zero_or_pos with rfl | hn
  · exact h_zero
  · exact h_pos hn

open _root_.Set in
/-- The rank of a value, the number of values below it, tells the values of an injective function apart.
(Tau Ceti: `Set.injective_ncard_setOf_lt`) -/
theorem Set.ncard_setOf_lt_injective {ι α : Type*} [Finite ι] [LinearOrder α] {f : ι → α}
    (hf : Function.Injective f) : Function.Injective fun a => {i | f i < f a}.ncard := by
  have h_ncard_lt (a b : ι) (hab : f a < f b) : {i | f i < f a}.ncard < {i | f i < f b}.ncard :=
    ncard_lt_ncard ⟨fun i hi => lt_trans hi hab, fun hsub => lt_irrefl (f a) (hsub hab)⟩
      (toFinite _)
  intro a b h
  have h_not_lt : ¬f a < f b := fun hlt => (h_ncard_lt a b hlt).ne h
  have h_not_gt : ¬f b < f a := fun hlt => (h_ncard_lt b a hlt).ne h.symm
  show a = b
  by_contra hne
  rcases lt_or_gt_of_ne (hf.ne hne) with hlt | hlt
  · exact h_not_lt hlt
  · exact h_not_gt hlt

end Paclib
