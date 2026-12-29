/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Nat.Init
import Paclib.Algebra.Ring.CompTypeclasses

/-!
# Composing a chain of semilinear maps

Mathlib composes two semilinear maps, `M₁ → M₂ → M₃`, over three rings with `RingHomCompTriple`. Here the rings `R 0, R 1, R 2, …` are
a `RingSystem`, there is a module `M n` over each of them, and `f n : M n → M (n + 1)` is semilinear. `RingSystem.chain S f` composes any
number of these maps:

  `M m → M (m + 1) → ⋯ → M n`, a semilinear map over `R m → R n`.

Chains in Mathlib's own terms would need a homomorphism and an instance of `RingHomCompTriple` for each new ring.

## Main results

* `RingSystem.chain_comp_chain`: the chain from `m` to `n`, then the one from `n` to `k`, is the one from `m` to `k`.
* `RingSystem.chain_injective`, `RingSystem.chain_surjective`: the chain is injective, or surjective, if each map in it is.
-/

namespace Paclib.RingSystem

open Function

variable {R : ℕ → Type*} [∀ n, Semiring (R n)] (S : RingSystem R) {M : ℕ → Type*} [∀ n, AddCommMonoid (M n)] [∀ n, Module (R n) (M n)]
  (f : ∀ n, M n →ₛₗ[S.map n.le_succ] M (n + 1)) {k m n : ℕ}

/-- The composition `M m → M (m + 1) → ⋯ → M n` of semilinear maps over a system of rings. -/
def chain (hmn : m ≤ n) : M m →ₛₗ[S.map hmn] M n :=
  Nat.leRec (motive := fun n hmn ↦ M m →ₛₗ[S.map hmn] M n)
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun r x ↦ by rw [S.map_self]; rfl }
    (fun n _ g ↦ (f n).comp g) hmn

@[simp]
theorem chain_self (x : M m) : S.chain f (le_refl m) x = x := by
  rw [chain, Nat.leRec_self]
  rfl

theorem chain_succ (hmn : m ≤ n) : S.chain f (hmn.trans n.le_succ) = (f n).comp (S.chain f hmn) :=
  Nat.leRec_succ ..

/-- One map is a chain of length one. -/
theorem chain_one (n : ℕ) : S.chain f n.le_succ = f n := by
  ext x
  rw [S.chain_succ f (le_refl n), LinearMap.comp_apply, chain_self]

theorem chain_comp_chain (hmn : m ≤ n) (hnk : n ≤ k) : (S.chain f hnk).comp (S.chain f hmn) = S.chain f (hmn.trans hnk) := by
  have h_self : (S.chain f (Nat.le_refl n)).comp (S.chain f hmn) = S.chain f (hmn.trans (Nat.le_refl n)) := by
    ext x
    simp
  have h_succ (k : ℕ) (hnk : n ≤ k) (ih : (S.chain f hnk).comp (S.chain f hmn) = S.chain f (hmn.trans hnk)) :
      (S.chain f (Nat.le_succ_of_le hnk)).comp (S.chain f hmn) = S.chain f (hmn.trans (Nat.le_succ_of_le hnk)) := by
    rw [S.chain_succ f hnk, S.chain_succ f (hmn.trans hnk), ← ih]
    rfl
  show (S.chain f hnk).comp (S.chain f hmn) = S.chain f (hmn.trans hnk)
  induction k, hnk using Nat.le_induction with
  | base => exact h_self
  | succ k hnk ih => exact h_succ k hnk ih

/-- A chain is injective if each map in it is. -/
theorem chain_injective (hmn : m ≤ n) (hf : ∀ l, m ≤ l → l < n → Injective (f l)) : Injective (S.chain f hmn) := by
  have h_self : Injective (S.chain f (Nat.le_refl m)) := by
    intro x y h
    simpa using h
  have h_succ (n : ℕ) (hmn : m ≤ n) (ih : (∀ l, m ≤ l → l < n → Injective (f l)) → Injective (S.chain f hmn))
      (hf : ∀ l, m ≤ l → l < n + 1 → Injective (f l)) : Injective (S.chain f (Nat.le_succ_of_le hmn)) := by
    rw [S.chain_succ f hmn]
    exact (hf n hmn n.lt_succ_self).comp (ih fun l hl hln ↦ hf l hl (hln.trans n.lt_succ_self))
  show Injective (S.chain f hmn)
  induction n, hmn using Nat.le_induction with
  | base => exact h_self
  | succ n hmn ih => exact h_succ n hmn ih hf

/-- A chain is surjective if each map in it is. -/
theorem chain_surjective (hmn : m ≤ n) (hf : ∀ l, m ≤ l → l < n → Surjective (f l)) : Surjective (S.chain f hmn) := by
  have h_self : Surjective (S.chain f (Nat.le_refl m)) := by
    intro x
    exact ⟨x, S.chain_self f x⟩
  have h_succ (n : ℕ) (hmn : m ≤ n) (ih : (∀ l, m ≤ l → l < n → Surjective (f l)) → Surjective (S.chain f hmn))
      (hf : ∀ l, m ≤ l → l < n + 1 → Surjective (f l)) : Surjective (S.chain f (Nat.le_succ_of_le hmn)) := by
    rw [S.chain_succ f hmn]
    exact (hf n hmn n.lt_succ_self).comp (ih fun l hl hln ↦ hf l hl (hln.trans n.lt_succ_self))
  show Surjective (S.chain f hmn)
  induction n, hmn using Nat.le_induction with
  | base => exact h_self
  | succ n hmn ih => exact h_succ n hmn ih hf

end Paclib.RingSystem
