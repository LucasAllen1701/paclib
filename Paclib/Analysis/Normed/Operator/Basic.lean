/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Analysis.Normed.Operator.Basic
import Paclib.Algebra.Module.LinearMap.Defs

/-!
# Norms in a chain of semilinear maps

What `ContinuousLinearMap.opNorm_comp_le` says about two maps over three fields, for a chain of any length over a system of fields
(`Paclib.RingSystem.chain`).
-/

namespace Paclib.RingSystem

variable {K : ℕ → Type*} [∀ n, NontriviallyNormedField (K n)] (S : RingSystem K) {E : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)]
  [∀ n, NormedSpace (K n) (E n)] (f : ∀ n, E n →SL[S.map n.le_succ] E (n + 1)) {m n : ℕ}

/-- A chain of continuous semilinear maps stretches a vector at most by the product of their norms. Only the homomorphism from each field
to the next has to preserve the norm. -/
theorem norm_chain_le_prod_Ico_norm_mul_norm [∀ n : ℕ, RingHomIsometric (S.map n.le_succ)] (hmn : m ≤ n) (x : E m) :
    ‖S.chain (fun n ↦ (f n).toLinearMap) hmn x‖ ≤ (∏ i ∈ Finset.Ico m n, ‖f i‖) * ‖x‖ := by
  have h_self : ‖S.chain (fun m ↦ (f m).toLinearMap) (Nat.le_refl m) x‖ ≤ (∏ i ∈ Finset.Ico m m, ‖f i‖) * ‖x‖ := by
    simp
  have h_succ (n : ℕ) (hmn : m ≤ n) (ih : ‖S.chain (fun n ↦ (f n).toLinearMap) hmn x‖ ≤ (∏ i ∈ Finset.Ico m n, ‖f i‖) * ‖x‖) :
      ‖S.chain (fun n ↦ (f n).toLinearMap) (Nat.le_succ_of_le hmn) x‖ ≤ (∏ i ∈ Finset.Ico m (n + 1), ‖f i‖) * ‖x‖ := by
    rw [S.chain_succ _ hmn, Finset.prod_Ico_succ_top hmn, mul_comm _ ‖f n‖, mul_assoc]
    exact (f n).le_opNorm_of_le ih
  show ‖S.chain (fun n ↦ (f n).toLinearMap) hmn x‖ ≤ (∏ i ∈ Finset.Ico m n, ‖f i‖) * ‖x‖
  induction n, hmn using Nat.le_induction with
  | base => exact h_self
  | succ n hmn ih => exact h_succ n hmn ih

end Paclib.RingSystem
