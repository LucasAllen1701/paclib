/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.RingTheory.Valuation.Basic`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Valuation _root_.Set in
/-- If `v ≤ 1` on the scalars `R` and `v < γ` on a set `s`, where `γ ≠ 0`, then `v < γ` on the
`R`-span of `s`. (abc-lean: `Valuation.lt_of_mem_span`) -/
theorem Valuation.lt_of_mem_span {R K Γ : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {γ : Γ} {s : Set K} {x : K}
    (hx : x ∈ Submodule.span R s) (hγ : γ ≠ 0) (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1)
    (generators : ∀ y ∈ s, v y < γ) :
    v x < γ := by
  have h_map_sum_univ_smul_lt (n : ℕ) (c : Fin n → R) (y : Fin n → ↑s) : v (∑ i, c i • ↑(y i)) < γ := by
    refine v.map_sum_lt hγ fun i _ => ?_
    grw [Algebra.smul_def, v.map_mul, scalars, one_mul]
    exact generators _ (y i).2
  show v x < γ
  obtain ⟨n, c, y, rfl⟩ := Submodule.mem_span_set'.1 hx
  exact h_map_sum_univ_smul_lt n c y

/-- If `v ≤ 1` on the scalars `R` and `v ≤ γ` on a set `s`, then `v ≤ γ` on the `R`-span of `s`.
(abc-lean: `Valuation.le_of_mem_span`) -/
theorem Valuation.le_of_mem_span {R K Γ : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {γ : Γ} {s : Set K} {x : K}
    (hx : x ∈ Submodule.span R s) (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1)
    (generators : ∀ y ∈ s, v y ≤ γ) :
    v x ≤ γ :=
  le_of_forall_gt fun _ lt =>
    Paclib.Valuation.lt_of_mem_span v hx lt.ne_zero scalars fun y hy => (generators y hy).trans_lt lt

/-- If `v ≤ 1` on the scalars `R`, then some member of `s` is as large as a given member `x` of
the `R`-span of `s` with `v x ≠ 0`. (abc-lean: `Valuation.exists_le_of_mem_span`) -/
theorem Valuation.exists_le_of_mem_span {R K Γ : Type*} [CommSemiring R] [CommRing K]
    [Algebra R K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {s : Set K} {x : K}
    (hx : x ∈ Submodule.span R s) (ne : v x ≠ 0) (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1) :
    ∃ y ∈ s, v x ≤ v y := by
  by_contra! small
  exact (Paclib.Valuation.lt_of_mem_span v hx ne scalars small).false

end Paclib
