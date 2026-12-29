/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Algebra.Module.Submodule.Range
import Paclib.Algebra.Module.LinearMap.Defs

/-!
# Kernels and ranges in a chain of semilinear maps

What `LinearMap.ker_comp_of_ker_eq_bot` and `LinearMap.range_comp` say about two maps over three rings, for a chain of any length over a
system of rings (`Paclib.RingSystem.chain`).
-/

namespace Paclib.RingSystem

open LinearMap

variable {R : ℕ → Type*} [∀ n, Semiring (R n)] (S : RingSystem R) {M : ℕ → Type*} [∀ n, AddCommMonoid (M n)] [∀ n, Module (R n) (M n)]
  (f : ∀ n, M n →ₛₗ[S.map n.le_succ] M (n + 1)) {k m n : ℕ}

/-- The kernels grow along a chain. -/
theorem ker_chain_mono (hmn : m ≤ n) (hnk : n ≤ k) : ker (S.chain f hmn) ≤ ker (S.chain f (hmn.trans hnk)) := by
  rw [← S.chain_comp_chain f hmn hnk]
  exact ker_le_ker_comp _ _

/-- The kernel of a chain does not change after `n` if the maps after `n` have trivial kernels. -/
theorem ker_chain_eq_of_ker_eq_bot (hmn : m ≤ n) (hnk : n ≤ k) (hf : ∀ l, n ≤ l → l < k → ker (f l) = ⊥) :
    ker (S.chain f (hmn.trans hnk)) = ker (S.chain f hmn) := by
  have h_succ (k : ℕ) (hnk : n ≤ k)
      (ih : (∀ l, n ≤ l → l < k → ker (f l) = ⊥) → ker (S.chain f (hmn.trans hnk)) = ker (S.chain f hmn))
      (hf : ∀ l, n ≤ l → l < k + 1 → ker (f l) = ⊥) :
      ker (S.chain f (hmn.trans (Nat.le_succ_of_le hnk))) = ker (S.chain f hmn) := by
    rw [S.chain_succ f (hmn.trans hnk), ker_comp_of_ker_eq_bot _ (hf k hnk k.lt_succ_self)]
    exact ih fun l hl hlk ↦ hf l hl (hlk.trans k.lt_succ_self)
  show ker (S.chain f (hmn.trans hnk)) = ker (S.chain f hmn)
  induction k, hnk using Nat.le_induction with
  | base => rfl
  | succ k hnk ih => exact h_succ k hnk ih hf

/-- The range of a chain is the image of the range of its first part. Only the homomorphism from each ring to the next has to be
surjective. -/
theorem range_chain [∀ n : ℕ, RingHomSurjective (S.map n.le_succ)] (hmn : m ≤ n) (hnk : n ≤ k) :
    range (S.chain f (hmn.trans hnk)) = (range (S.chain f hmn)).map (S.chain f hnk) := by
  rw [← S.chain_comp_chain f hmn hnk, range_comp]

end Paclib.RingSystem
