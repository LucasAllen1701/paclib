/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/constantterm/gln (commit 9924a35), Apache 2.0.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.BigOperators.Intervals`.

## From gln

The lemmas marked "gln" are adapted from the folder `ForMathlib` of constantterm's gln, which is under the Apache 2.0 licence, as paclib is.
`docs/gln.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Nat.two_mul_sum_Icc_one_id (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  have h_two_mul_sum_Icc_one_add_one_id : ∀ m, 2 * ∑ i ∈ Finset.Icc 1 m, i = m * (m + 1) → 2 * ∑ i ∈ Finset.Icc 1 (m + 1), i = (m + 1) * (m + 1 + 1) :=
    fun m h => by rw [Finset.sum_Icc_succ_top (by omega), mul_add, h]; ring
  show 2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1)
  exact Nat.rec rfl h_two_mul_sum_Icc_one_add_one_id n

/-- If `f n = f 0`, then a shift by one does not change the product of `f` over the first `n` numbers. -/
@[to_additive sum_range_add_one_of_eq /-- If `f n = f 0`, then a shift by one does not change the sum of `f` over the first `n` numbers. -/]
theorem Finset.prod_range_add_one_of_eq {M : Type*} [CommMonoid M] {f : ℕ → M} {n : ℕ} (h : f n = f 0) :
    ∏ i ∈ Finset.range n, f (i + 1) = ∏ i ∈ Finset.range n, f i := by
  have h_succ (m : ℕ) (hm : f (m + 1) = f 0) : ∏ i ∈ Finset.range (m + 1), f (i + 1) = ∏ i ∈ Finset.range (m + 1), f i := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ', hm]
  show ∏ i ∈ Finset.range n, f (i + 1) = ∏ i ∈ Finset.range n, f i
  cases n with
  | zero => rfl
  | succ m => exact h_succ m h

/-- The product of a function with period `p` over `d` periods. (gln: `HerbrandQuotient.prod_range_mul_of_periodic`) -/
theorem Function.Periodic.prod_range_mul {M : Type*} [CommMonoid M] {f : ℕ → M} {p : ℕ} (h : Function.Periodic f p) (d : ℕ) :
    ∏ i ∈ Finset.range (p * d), f i = (∏ i ∈ Finset.range p, f i) ^ d := by
  have h_add (d i : ℕ) : f (p * d + i) = f i := by
    rw [add_comm, mul_comm]
    exact h.nat_mul d i
  have h_zero : ∏ i ∈ Finset.range (p * 0), f i = (∏ i ∈ Finset.range p, f i) ^ 0 := by simp
  have h_succ (d : ℕ) (hd : ∏ i ∈ Finset.range (p * d), f i = (∏ i ∈ Finset.range p, f i) ^ d) :
      ∏ i ∈ Finset.range (p * (d + 1)), f i = (∏ i ∈ Finset.range p, f i) ^ (d + 1) := by
    simp only [mul_add_one, Finset.prod_range_add, h_add, hd, pow_succ]
  show ∏ i ∈ Finset.range (p * d), f i = (∏ i ∈ Finset.range p, f i) ^ d
  exact Nat.rec h_zero h_succ d

section
variable {M : Type*} [CommGroup M]

/-- For a homomorphism `σ` from a commutative group to itself, the product of `σ^[i] (σ x / x)` over `i < n` telescopes. -/
theorem Finset.prod_range_iterate_div (σ : M →* M) (n : ℕ) (x : M) : ∏ i ∈ Finset.range n, σ^[i] (σ x / x) = σ^[n] x / x := by
  simpa only [iterate_map_div, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Function.iterate_zero_apply]
    using Finset.prod_range_div (fun i => σ^[i] x) n

/-- For the norm `N x = ∏ i < n, σ^[i] x` of a homomorphism `σ`, the quotient `σ (N x) / N x` telescopes. (gln:
`HerbrandQuotient.apply_normMap`, for `σ^[n] = id`) -/
theorem Finset.map_prod_range_iterate_div_prod_range (σ : M →* M) (n : ℕ) (x : M) :
    σ (∏ i ∈ Finset.range n, σ^[i] x) / ∏ i ∈ Finset.range n, σ^[i] x = σ^[n] x / x := by
  simpa only [map_prod, ← Finset.prod_div_distrib, ← Function.iterate_succ_apply', Nat.succ_eq_add_one, Function.iterate_zero_apply]
    using Finset.prod_range_div (fun i => σ^[i] x) n

end

end Paclib
