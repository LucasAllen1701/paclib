/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Algebra.Operations`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Submodule _root_.Set in
/-- The `n`-th power of the span of a family is spanned by the products of `n` of its members,
with repetition allowed. (abc-lean: `Submodule.span_range_pow`) -/
theorem Submodule.span_range_pow {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {ι : Type*} (x : ι → A) (n : ℕ) :
    span R (range x) ^ n = span R (range fun ν : Fin n → ι => ∏ i, x (ν i)) := by
  rw [span_pow]
  congr 1
  ext a
  simp only [Set.mem_pow, List.prod_ofFn]
  exact Set.rangeFactorization_surjective.comp_left.exists

open _root_.Submodule in
/-- Multiplication by a nonzero element of a domain preserves the dimension of a submodule.
(abc-lean: `Submodule.finrank_span_singleton_mul`) -/
theorem Submodule.finrank_span_singleton_mul {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [IsDomain A] {a : A} (ha : a ≠ 0) (P : Submodule R A) :
    Module.finrank R ((R ∙ a) * P : Submodule R A) = Module.finrank R P := by
  rw [span_singleton_mul]
  exact (P.equivMapOfInjective (LinearMap.mulLeft R a) (mul_right_injective₀ ha)).finrank_eq.symm

open _root_.Submodule _root_.Set in
/-- The values at a family `x` of the homogeneous polynomials of degree `n` form the `n`-th power
of the span of `x`. (abc-lean: `Submodule.map_homogeneousSubmodule_aeval`) -/
theorem Submodule.map_homogeneousSubmodule_aeval {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {ι : Type*} (x : ι → A) (n : ℕ) :
    (MvPolynomial.homogeneousSubmodule ι R n).map (MvPolynomial.aeval x).toLinearMap = span R
      (range x) ^ n := by
  rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow,
    MvPolynomial.homogeneousSubmodule_one_eq_span_X, map_span, ← Set.range_comp]
  simp [Function.comp_def]

open _root_.Submodule _root_.Set in
/-- An element lies in the `n`-th power of the span of a family `x` if and only if it is the value
at `x` of a homogeneous polynomial of degree `n`. (abc-lean: `Submodule.mem_span_range_pow_iff`)
-/
theorem Submodule.mem_span_range_pow_iff {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {ι : Type*} {x : ι → A} {n : ℕ} {y : A} :
    y ∈ span R (range x) ^ n ↔ ∃ F : MvPolynomial ι R, F.IsHomogeneous n ∧ MvPolynomial.aeval x F
      = y := by
  simp [← map_homogeneousSubmodule_aeval]

end Paclib
