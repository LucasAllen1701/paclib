/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Multiset.Fintype`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset _root_.Multiset in
/-- A multiset is the multiset of values of a function on any finite type of the right size.
(Tau Ceti: `Multiset.exists_map_univ_eq`) -/
theorem Multiset.exists_map_univ_eq {X S : Type*} [Fintype X] (s : Multiset S) (h : s.card = Fintype.card X) :
    ∃ f : X → S, Finset.univ.val.map f = s := by
  classical
  let e : X ≃ s := Fintype.equivOfCardEq (by simp [h])
  show ∃ f : X → S, Finset.univ.val.map f = s
  refine ⟨(fun x : s => (x : S)) ∘ e, ?_⟩
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Multiset.map_univ_coe]

open _root_.Multiset in
/-- (Tau Ceti: `Multiset.Nodup.coe_injective`) -/
theorem Multiset.Nodup.coe_injective {α : Type*} [DecidableEq α] {m : Multiset α} (h : m.Nodup) : Function.Injective fun x : m => (x : α) := by
  have h_snd_eq_zero (x : m) : (x.2 : ℕ) = 0 := Nat.lt_one_iff.1 (x.2.2.trans_eq (count_eq_one_of_mem h coe_mem))
  show Function.Injective fun x : m => (x : α)
  exact fun x y hxy => (coeEmbedding m).injective (Prod.ext hxy ((h_snd_eq_zero x).trans (h_snd_eq_zero y).symm))

/-- Two families have the same multiset of values if and only if a permutation of the index type takes one to the other.
(Tau Ceti: `Function.exists_perm_of_map_univ_eq`, there one direction) -/
theorem Multiset.map_val_univ_eq_map_val_univ_iff {ι α : Type*} [Fintype ι] {f g : ι → α} :
    Finset.univ.val.map f = Finset.univ.val.map g ↔ ∃ σ : Equiv.Perm ι, g ∘ σ = f := by
  classical
  have h_count_map_val_univ (h : Finset.univ.val.map f = Finset.univ.val.map g) (a : α) :
      Multiset.count a (Multiset.map f Finset.univ.val) = Multiset.count a (Multiset.map g Finset.univ.val) :=
    congrArg (Multiset.count a) h
  have h_card (h : Finset.univ.val.map f = Finset.univ.val.map g) (a : α) :
      Fintype.card {i // f i = a} = Fintype.card {i // g i = a} := by
    simpa [Multiset.count_map, Fintype.card_subtype, eq_comm, Finset.card_def] using h_count_map_val_univ h a
  have h_map_val_univ : (∃ (σ : Equiv.Perm ι), g ∘ ⇑σ = f) → Finset.univ.val.map f = Finset.univ.val.map g := by
    rintro ⟨σ, rfl⟩
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  have h_exists_comp_eq : Finset.univ.val.map f = Finset.univ.val.map g → ∃ σ : Equiv.Perm ι, g ∘ σ = f := by
    intro h
    exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight fun a => Fintype.equivOfCardEq (h_card h a)).trans (Equiv.sigmaFiberEquiv g)),
      funext fun i => (Fintype.equivOfCardEq (h_card h (f i)) ⟨i, rfl⟩).2⟩
  show Finset.univ.val.map f = Finset.univ.val.map g ↔ ∃ σ : Equiv.Perm ι, g ∘ σ = f
  constructor
  · exact h_exists_comp_eq
  · exact h_map_val_univ

end Paclib
