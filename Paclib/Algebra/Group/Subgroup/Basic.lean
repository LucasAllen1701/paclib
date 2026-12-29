/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Group.Subgroup.Basic`

## From CFSG

The lemmas marked "CFSG" are adapted from AxiomMath's formalization of the classification of finite simple groups, which is under the
Apache 2.0 licence, as paclib is. `docs/cfsg.md` says how they were chosen.
-/

namespace Paclib

variable {G : Type*} [Group G]

/-- If `t` normalizes `L` and `l ∈ L`, then `(t * l) ^ n` is `t ^ n` times an element of `L`. (CFSG: a step of
`GroupTheory.exists_pow_prime_pow_mem_of_mem_sup`) -/
theorem Subgroup.pow_inv_mul_mul_pow_mem {L : Subgroup G} {t l : G} (ht : t ∈ Subgroup.normalizer (L : Set G)) (hl : l ∈ L) (n : ℕ) :
    (t ^ n)⁻¹ * (t * l) ^ n ∈ L := by
  have h_zero : (t ^ 0)⁻¹ * (t * l) ^ 0 ∈ L := by simp
  have h_succ (n : ℕ) (ih : (t ^ n)⁻¹ * (t * l) ^ n ∈ L) : (t ^ (n + 1))⁻¹ * (t * l) ^ (n + 1) ∈ L := by
    rw [show (t ^ (n + 1))⁻¹ * (t * l) ^ (n + 1) = t⁻¹ * ((t ^ n)⁻¹ * (t * l) ^ n) * t * l by
      simp only [pow_succ, mul_inv_rev, mul_assoc]]
    exact mul_mem ((_root_.Subgroup.mem_normalizer_iff''.1 ht _).1 ih) hl
  show (t ^ n)⁻¹ * (t * l) ^ n ∈ L
  induction n with
  | zero => exact h_zero
  | succ n ih => exact h_succ n ih

end Paclib
