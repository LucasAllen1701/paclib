/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Embedding
import Mathlib.Data.Prod.Lex
import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.SetTheory.Cardinal.Order`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Set in
/-- If only finitely many values of `f` are at most `a`, for each `a`, then the index type can be listed with `f` increasing.
(Tau Ceti: `exists_equiv_monotone_comp_of_finite_setOf_le`) -/
theorem exists_equiv_nat_monotone_comp {ι α : Type*} [Infinite ι] [LinearOrder α]
    (f : ι → α) (hf : ∀ a, {i | f i ≤ a}.Finite) : ∃ e : ℕ ≃ ι, Monotone (f ∘ e) := by
  classical
  let key : ι → α ×ₗ Cardinal := fun i => toLex (f i, embeddingToCardinal i)
  have hkey : Function.Injective key := fun i j h =>
    embeddingToCardinal.injective (Prod.ext_iff.1 (toLex.injective h)).2
  have hkey_le {i j : ι} (h : key i ≤ key j) : f i ≤ f j := by
    simpa only [key, ofLex_toLex] using Prod.Lex.monotone_fst _ _ h
  have hfin (i : ι) : {j | key j < key i}.Finite :=
    (hf (f i)).subset fun _ hj => hkey_le (le_of_lt hj)
  let r : ι → ℕ := fun i => {j | key j < key i}.ncard
  have hr {i j : ι} (h : key i < key j) : r i < r j :=
    ncard_lt_ncard ⟨fun _ (hk : key _ < key i) => hk.trans h,
      fun hsub => lt_irrefl (key i) (hsub h)⟩ (hfin j)
  have hr_le {i j : ι} (h : r i ≤ r j) : key i ≤ key j := le_of_not_gt fun hlt =>
    (hr hlt).not_ge h
  have hr_inj : Function.Injective r := fun i j h =>
    hkey (le_antisymm (hr_le h.le) (hr_le h.ge))
  have h_infinite_coe_range : Infinite (range r) := (infinite_range_of_injective hr_inj).to_subtype
  let e : ℕ ≃ ι := (Nat.Subtype.orderIsoOfNat (range r)).toEquiv.trans
    (Equiv.ofInjective r hr_inj).symm
  have hre (m : ℕ) : r (e m) = Nat.Subtype.orderIsoOfNat (range r) m :=
    Equiv.apply_ofInjective_symm hr_inj _
  have hkmn (m n : ℕ) (hmn : m ≤ n) : key (e m) ≤ key (e n) :=
    hr_le (by
      rw [hre, hre]
      exact (Nat.Subtype.orderIsoOfNat (range r)).monotone hmn)
  show ∃ e : ℕ ≃ ι, Monotone (f ∘ e)
  refine ⟨e, fun m n hmn => ?_⟩
  exact hkey_le (hkmn m n hmn)

end Paclib
