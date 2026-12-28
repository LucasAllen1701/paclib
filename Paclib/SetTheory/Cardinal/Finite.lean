/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.SetTheory.Cardinal.Finite`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Nat in
/-- (Tau Ceti: `Nat.card_pi_eq_prod_of_card_eq_one`) -/
theorem Nat.card_pi_eq_prod_of_card_eq_one {ι : Type*} {X : ι → Type*} (s : Finset ι)
    (hX : ∀ i ∉ s, Nat.card (X i) = 1) :
    Nat.card (∀ i, X i) = ∏ i ∈ s, Nat.card (X i) := by
  classical
  have h_subsingleton_and_nonempty (i : {i // i ∉ s}) := Nat.card_eq_one_iff_unique.mp (hX i.1 i.2)
  have h_subsingleton (i : {i // i ∉ s}) : Subsingleton (X i) := (h_subsingleton_and_nonempty i).1
  have h_nonempty (i : {i // i ∉ s}) : Nonempty (X i) := (h_subsingleton_and_nonempty i).2
  show Nat.card (∀ i, X i) = ∏ i ∈ s, Nat.card (X i)
  rw [Nat.card_congr (Equiv.piEquivPiSubtypeProd (· ∈ s) X), Nat.card_prod,
    Nat.card_unique (α := ∀ i : {i // i ∉ s}, X i), mul_one, Nat.card_pi]
  exact Finset.prod_coe_sort s fun i => Nat.card (X i)

open _root_.Nat in
/-- (Tau Ceti: `Nat.card_sigma_eq_finsum`) -/
theorem Nat.card_sigma_eq_finsum_card {ι : Type*} (β : ι → Type*) [∀ i, Finite (β i)] :
    Nat.card (Σ i, β i) = ∑ᶠ i, Nat.card (β i) := by
  set s := Function.support fun i => Nat.card (β i)
  have e : (Σ i : s, β i) ≃ Σ i, β i := Equiv.sigmaSubtypeEquivOfSubset β (· ∈ s)
    fun i x => have : Nonempty (β i) := ⟨x⟩; Nat.card_pos.ne'
  have this_1 (hs : s.Finite) : Fintype ↑s := hs.fintype
  have h_card_sigma (this : Fintype ↑s) : Nat.card ((i : ↑s) × β ↑i) = ∑ᶠ (i : ι), Nat.card (β i) := by
    rw [Nat.card_sigma, ← finsum_mem_support, ← finsum_set_coe_eq_finsum_mem,
      finsum_eq_sum_of_fintype]
  have h_infinite_of_not_finite (hs : ¬s.Finite) : Infinite s := Set.infinite_coe_iff.mpr hs
  have h_nonempty (i : s) : Nonempty (β i) := (Nat.card_ne_zero.mp i.2).1
  have h_card_sigma_of_not_finite (hs : ¬s.Finite) [Infinite s] : Nat.card ((i : ↑s) × β ↑i) = ∑ᶠ (i : ι), Nat.card (β i) := by
    rw [Nat.card_eq_zero_of_infinite, finsum_of_infinite_support hs]
  have h_card_sigma_eq_finsum_card (hs : ¬s.Finite) (this : Infinite s) : Nat.card ((i : ↑s) × β ↑i) = ∑ᶠ (i : ι), Nat.card (β i) := h_card_sigma_of_not_finite hs
  have h_of_not_finite (hs : ¬s.Finite) : Nat.card ((i : ↑s) × β ↑i) = ∑ᶠ (i : ι), Nat.card (β i) :=
    h_card_sigma_eq_finsum_card hs (h_infinite_of_not_finite hs)
  show Nat.card (Σ i, β i) = ∑ᶠ i, Nat.card (β i)
  rw [← Nat.card_congr e]
  by_cases hs : s.Finite
  · exact h_card_sigma (this_1 hs)
  · exact h_of_not_finite hs

open _root_.Nat in
/-- (Tau Ceti: `Nat.card_sigma_of_forall_card_eq`) -/
theorem Nat.card_sigma_of_card_eq {α : Type*} {β : α → Type*} {d : ℕ}
    (h : ∀ a, Nat.card (β a) = d) : Nat.card (Sigma β) = d * Nat.card α := by
  have h_infinite {a : α} (ha : Infinite (β a)) : Infinite (Sigma β) := Infinite.of_injective (Sigma.mk a) sigma_mk_injective
  have h_isEmpty (h0 : ∀ a, Nat.card (β a) = 0) (hβ : ¬∃ a, Infinite (β a)) : IsEmpty (Sigma β) :=
    isEmpty_sigma.2 fun a => (Nat.card_eq_zero.1 (h0 a)).resolve_right (not_exists.1 hβ a)
  have h_of_exists_infinite (hβ : ∃ a, Infinite (β a)) : Nat.card (Sigma β) = 0 := Nat.card_eq_zero.2 (.inr (hβ.elim fun _ ha => h_infinite ha))
  have h_of_forall_finite (h0 : ∀ a, Nat.card (β a) = 0) (hβ : ¬∃ a, Infinite (β a)) : Nat.card (Sigma β) = 0 :=
    Nat.card_eq_zero.2 (.inl (h_isEmpty h0 hβ))
  have h_zero (h0 : ∀ a, Nat.card (β a) = 0) : Nat.card (Sigma β) = 0 := by
    by_cases hβ : ∃ a, Infinite (β a)
    · exact h_of_exists_infinite hβ
    · exact h_of_forall_finite h0 hβ
  have h_equiv (hd : d ≠ 0) (a : α) : Nonempty (β a ≃ Fin d) :=
    ⟨(Nat.equivFinOfCardPos (by rwa [h a])).trans (finCongr (h a))⟩
  have h_ne_zero (hd : d ≠ 0) : Nat.card (Sigma β) = d * Nat.card α := by
    rw [Nat.card_congr ((Equiv.sigmaCongrRight fun a => (h_equiv hd a).some).trans (Equiv.sigmaEquivProd α (Fin d))),
      Nat.card_prod, Nat.card_fin, mul_comm]
  have h_of_eq_zero (h : ∀ a, Nat.card (β a) = 0) : Nat.card (Sigma β) = 0 * Nat.card α := (h_zero h).trans (zero_mul _).symm
  show Nat.card (Sigma β) = d * Nat.card α
  rcases eq_or_ne d 0 with rfl | hd
  · exact h_of_eq_zero h
  · exact h_ne_zero hd

open _root_.Nat in
/-- (Tau Ceti: `Nat.Coprime.subsingleton_of_infinite`) -/
theorem Nat.Coprime.subsingleton_of_infinite {α β : Type*} [Infinite α]
    (h : (Nat.card α).Coprime (Nat.card β)) : Subsingleton β := by
  have h_card_eq_one : Nat.card β = 1 := by
    rwa [Nat.card_eq_zero_of_infinite, Nat.coprime_zero_left] at h
  show Subsingleton β
  exact (Nat.card_eq_one_iff_unique.mp h_card_eq_one).1

/-- (Tau Ceti: `nonempty_equiv_of_enatCard_eq`) -/
theorem ENat.nonempty_equiv_of_card_eq {α β : Type*} [Countable α] [Countable β]
    (h : ENat.card α = ENat.card β) : Nonempty (α ≃ β) := by
  have h_finite_iff : Finite α ↔ Finite β := by
    rw [← ENat.card_lt_top, h, ENat.card_lt_top]
  have h_infinite_iff : Infinite α ↔ Infinite β := by
    rw [← not_finite_iff_infinite, h_finite_iff, not_finite_iff_infinite]
  have h_natCard_eq (hα : Finite α) (hβ : Finite β) : Nat.card α = Nat.card β := by
    simpa [ENat.card_eq_coe_natCard] using h
  have h_of_finite (hα : Finite α) (hβ : Finite β) : Nonempty (α ≃ β) := Finite.card_eq.1 (h_natCard_eq hα hβ)
  have h_of_infinite (hα : Infinite α) (hβ : Infinite β) : Nonempty (α ≃ β) := nonempty_equiv_of_countable
  have h_finite [hα : Finite α] : Finite β := h_finite_iff.1 hα
  have h_infinite [hα : Infinite α] : Infinite β := h_infinite_iff.1 hα
  show Nonempty (α ≃ β)
  rcases finite_or_infinite α with hα | hα
  · exact h_of_finite hα h_finite
  · exact h_of_infinite hα h_infinite

/-- (Tau Ceti: `finite_of_natCast_card_ne_zero`) -/
theorem Nat.finite_of_natCast_card_ne_zero {α R : Type*} [AddMonoidWithOne R]
    (h : (Nat.card α : R) ≠ 0) : Finite α :=
  Nat.finite_of_card_ne_zero fun hcard => h (by simp [hcard])

end Paclib
