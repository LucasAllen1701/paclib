/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finsupp.Interval
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Finsupp.Interval`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finsupp _root_.Finset in
/-- The number of exponent vectors with entry `i` at most `r i`.
(Tau Ceti: `Finsupp.card_le_prod_of_forall_le`) -/
theorem Finsupp.card_le_prod_of_forall_le {σ : Type*} [Fintype σ] {s : Finset (σ →₀ ℕ)} {r : σ → ℕ}
    (h : ∀ m ∈ s, ∀ i, m i ≤ r i) : #s ≤ ∏ i, (r i + 1) := by
  classical
  set f : σ →₀ ℕ := equivFunOnFinite.symm r
  have hs : s ⊆ Iic f := fun m hm => mem_Iic.2 fun i => by simpa [f] using h m hm i
  have hf : #(Iic f) = ∏ i, (r i + 1) := by
    rw [card_Iic, prod_subset (subset_univ _) fun i _ hi => by
      simp [f, notMem_support_iff.1 hi]]
    simp [f]
  show #s ≤ ∏ i, (r i + 1)
  exact (card_le_card hs).trans hf.le

open _root_.Filter in
/-- Subtracting a fixed `d` has finite fibres.
(Tau Ceti: `Finsupp.tendsto_sub_cofinite`) -/
theorem Finsupp.tendsto_sub_cofinite {σ : Type*} (d : σ →₀ ℕ) :
    Tendsto (fun n : σ →₀ ℕ => n - d) cofinite cofinite := by
  classical
  exact Tendsto.cofinite_of_finite_preimage_singleton fun m =>
    ((Set.finite_Iic (m + d)).subset fun _ hn =>
      tsub_le_iff_right.1 (le_of_eq hn)).to_subtype

end Paclib
