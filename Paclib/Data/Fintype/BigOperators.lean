/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Fintype.BigOperators

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Data.Fintype.BigOperators`.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open Finset

/-- (crypto-notes: `Shared.Quantum.sum_oneQubit`) -/
theorem sum_funUnique {R : Type*} [AddCommMonoid R] (f : (Fin 1 → Bool) → R) :
    ∑ x, f x = f (fun _ => false) + f fun _ => true := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]; rfl

/-- (crypto-notes: `Shared.Quantum.sum_sumElim`) -/
theorem sum_sumElim {ι κ γ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype γ] [AddCommMonoid R]
    (f : (ι ⊕ κ → γ) → R) : ∑ z, f z = ∑ x, ∑ v, f (Sum.elim x v) := by
  rw [← (Equiv.sumArrowEquivProdArrow ι κ γ).symm.sum_comp, Fintype.sum_prod_type]; rfl

open _root_.Finset _root_.Fintype in
/-- The choice functions whose values on `I` are prescribed.
(Tau Ceti: `Fintype.card_filter_piFinset_forall_eq_of_forall_mem`) -/
theorem Fintype.card_filter_forall_eq_piFinset {ι : Type*} {κ : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ m, DecidableEq (κ m)] (s : ∀ m, Finset (κ m)) (I : Finset ι)
    {a : ∀ m ∈ I, κ m} (ha : ∀ m (hm : m ∈ I), a m hm ∈ s m) :
    #{h ∈ piFinset s | ∀ m (hm : m ∈ I), h m = a m hm} = ∏ m ∈ univ \ I, #(s m) := by
  have hbox : {h ∈ piFinset s | ∀ m (hm : m ∈ I), h m = a m hm} =
      piFinset fun m => if hm : m ∈ I then {a m hm} else s m := by
    grind
  show #{h ∈ piFinset s | ∀ m (hm : m ∈ I), h m = a m hm} = ∏ m ∈ univ \ I, #(s m)
  rw [hbox, card_piFinset, ← prod_sdiff (subset_univ I),
    Finset.prod_eq_one (s := I) fun m hm => by simp [hm], mul_one]
  exact Finset.prod_congr rfl fun m hm => by simp [(mem_sdiff.1 hm).2]

open _root_.Finset _root_.Fintype in
/-- (Tau Ceti: `Fintype.prod_card_eq_card_filter_piFinset_mul_prod`) -/
theorem Fintype.prod_card_eq_card_filter_piFinset_mul_prod {ι : Type*} {κ : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ m, DecidableEq (κ m)] (s : ∀ m, Finset (κ m)) (I : Finset ι)
    {a : ∀ m ∈ I, κ m} (ha : ∀ m (hm : m ∈ I), a m hm ∈ s m) :
    ∏ m, #(s m) = #{h ∈ piFinset s | ∀ m (hm : m ∈ I), h m = a m hm} * ∏ m ∈ I, #(s m) := by
  rw [Fintype.card_filter_forall_eq_piFinset s I ha, prod_sdiff (subset_univ I)]

open _root_.Finset _root_.Fintype in
/-- A product over the maps that agree with `f` away from `i` is a product over the value at `i`.
(Tau Ceti: `Fintype.prod_ite_eq_update`) -/
@[to_additive /-- (additive version) -/]
theorem Fintype.prod_ite_eq_update {ι α M : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] [CommMonoid M] (f : ι → α) (i : ι) (g : (ι → α) → M) :
    ∏ h, (if h = Function.update f i (h i) then g h else 1) = ∏ x, g (Function.update f i x) := by
  have h_eq_update_of_exists_update_eq (h : ι → α) : (∃ a, Function.update f i a = h) → h = Function.update f i (h i) := by
    rintro ⟨x, rfl⟩
    simp
  have h_exists_update_eq (h : ι → α) : h = Function.update f i (h i) → ∃ a, Function.update f i a = h := fun hh => ⟨h i, hh.symm⟩
  have himage : ({h | h = Function.update f i (h i)} : Finset (ι → α)) = univ.image (Function.update f i) := by
    ext h
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · exact h_exists_update_eq h
    · exact h_eq_update_of_exists_update_eq h
  show ∏ h, (if h = Function.update f i (h i) then g h else 1) = ∏ x, g (Function.update f i x)
  rw [← prod_filter]
  rw [himage, prod_image fun x _ y _ h => Function.update_injective f i h]

open _root_.Finset _root_.Fintype in
/-- (Tau Ceti: `Fintype.prod_fin_snoc`) -/
@[to_additive /-- (additive version) -/]
theorem Fintype.prod_fin_snoc {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, Fintype (α i)] {M : Type*}
    [CommMonoid M] (f : (∀ i, α i) → M) :
    ∏ s, f s = ∏ t : ∀ i : Fin n, α i.castSucc, ∏ y : α (Fin.last n), f (Fin.snoc t y) := by
  rw [← (Fin.snocEquiv α).prod_comp, Fintype.prod_prod_type, prod_comm]
  simp only [Fin.snocEquiv_apply]

open _root_.Finset in
/-- At most `|β| ^ r * r ^ |α|` functions take at most `r` values.
(Tau Ceti: `card_filter_card_image_le`) -/
theorem Fintype.card_filter_card_image_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    [DecidableEq α] [DecidableEq β] (r : ℕ) :
    #{f : α → β | #(univ.image f) ≤ r} ≤ Fintype.card β ^ r * r ^ Fintype.card α := by
  have h_extend_comp (f : α → β) (e : ↥(univ.image f) ↪ Fin r) :
      Function.extend e Subtype.val (fun _ => Classical.arbitrary β) ∘ (fun a => e ⟨f a, mem_image_of_mem f (mem_univ a)⟩) = f := by
    ext a
    exact e.injective.extend_apply Subtype.val _ ⟨f a, mem_image_of_mem f (mem_univ a)⟩
  have h_exists_comp_eq (f : α → β) (hf : #(univ.image f) ≤ r) : ∃ p : (Fin r → β) × (α → Fin r), p.1 ∘ p.2 = f := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥(univ.image f)) (β := Fin r) (by rwa [Fintype.card_coe, Fintype.card_fin])
    exact ⟨(_, _), h_extend_comp f e⟩
  have h_surjOn : Set.SurjOn (fun p : (Fin r → β) × (α → Fin r) => p.1 ∘ p.2) (univ : Finset ((Fin r → β) × (α → Fin r)))
      ({f : α → β | #(univ.image f) ≤ r} : Finset (α → β)) := by
    intro f hf
    simpa using h_exists_comp_eq f (by simpa using hf)
  show #{f : α → β | #(univ.image f) ≤ r} ≤ Fintype.card β ^ r * r ^ Fintype.card α
  simpa using card_le_card_of_surjOn _ h_surjOn

/-- (Tau Ceti: `Fintype.card_subtype_apply_eq_apply`) -/
theorem Fintype.card_subtype_apply_eq_apply {α β : Type*} [Fintype α] [Fintype β] {i j : α} (hij : i ≠ j)
    [Fintype {f : α → β // f i = f j}] : Fintype.card {f : α → β // f i = f j} = Fintype.card β ^ (Fintype.card α - 1) := by
  classical
  let e : {f : α → β // f i = f j} ≃ ({k // k ≠ i} → β) :=
    { toFun := fun f k => f.1 k
      invFun := fun g => ⟨fun k => if h : k = i then g ⟨j, hij.symm⟩ else g ⟨k, h⟩, by simp [hij.symm]⟩
      left_inv := fun f => Subtype.ext (funext fun k => by by_cases h : k = i <;> simp [h, f.2])
      right_inv := fun g => funext fun k => by simp [k.2] }
  show Fintype.card {f : α → β // f i = f j} = Fintype.card β ^ (Fintype.card α - 1)
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

end Paclib
