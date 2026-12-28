/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
The theorems and their proofs are adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
`TauCeti/Data/Matrix/Scaling/Basic.lean`, `Sinkhorn/Basic.lean` and `Sinkhorn/Rate.lean`.
Copyright (c) 2026 The Tau Ceti contributors. Authors: the Tau Ceti contributors.
-/
import TauCeti.Data.Matrix.Sinkhorn.Rate

/-!
# Sinkhorn scalings as one structure

`Matrix.IsSinkhornScaling` is the bundle that comes first in Tau Ceti (docs/bundles.md): `P` is the matrix `diag(u) K diag(v)`, with
`K`, `u` and `v` strictly positive, and it has row sums `a` and column sums `b`.

First come the facts about the structure that the original proofs work out again each time. Then come the theorems that have the
bundle, stated and proved with the structure. The last section gives the originals back, with their statements unchanged.

This file is not part of paclib's build, because it imports Tau Ceti. docs/bundles.md says how to check it.
-/

open Real TauCeti Filter Topology

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `P` is the **Sinkhorn scaling** of the kernel `K` with row sums `a` and column sums `b`: it is `diag(u) K diag(v)`, and `K`, `u` and
`v` are strictly positive. -/
structure IsSinkhornScaling (P K : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) (a : ι → ℝ) (b : κ → ℝ) : Prop where
  scaling : IsDiagonalScaling P K u v
  marginals : HasMarginals P a b
  kernel_pos : ∀ i j, 0 < K i j
  left_pos : ∀ i, 0 < u i
  right_pos : ∀ j, 0 < v j

namespace IsSinkhornScaling

variable {P Q K : Matrix ι κ ℝ} {u u' u₀ : ι → ℝ} {v v' : κ → ℝ} {a : ι → ℝ} {b : κ → ℝ}

/-! ## Facts about the structure -/

theorem row_sum (h : IsSinkhornScaling P K u v a b) (i : ι) : ∑ j, P i j = a i := h.marginals.1 i

theorem col_sum (h : IsSinkhornScaling P K u v a b) (j : κ) : ∑ i, P i j = b j := h.marginals.2 j

theorem pos (h : IsSinkhornScaling P K u v a b) (i : ι) (j : κ) : 0 < P i j :=
  h.scaling.pos h.kernel_pos h.left_pos h.right_pos i j

theorem row_pos [Nonempty κ] (h : IsSinkhornScaling P K u v a b) (i : ι) : 0 < a i :=
  h.row_sum i ▸ h.scaling.sum_row_pos h.kernel_pos h.left_pos h.right_pos i

theorem col_pos [Nonempty ι] (h : IsSinkhornScaling P K u v a b) (j : κ) : 0 < b j :=
  h.col_sum j ▸ h.scaling.sum_col_pos h.kernel_pos h.left_pos h.right_pos j

/-- Rows and columns play the same part. -/
theorem transpose (h : IsSinkhornScaling P K u v a b) : IsSinkhornScaling Pᵀ Kᵀ v u b a where
  scaling := h.scaling.transpose
  marginals := ⟨h.col_sum, h.row_sum⟩
  kernel_pos j i := h.kernel_pos i j
  left_pos := h.right_pos
  right_pos := h.left_pos

/-- The hypotheses that Tau Ceti uses: `a` is positive instead of `u`. -/
theorem of_row_pos (hP : IsDiagonalScaling P K u v) (hPm : HasMarginals P a b) (hK : ∀ i j, 0 < K i j) (ha : ∀ i, 0 < a i)
    (hv : ∀ j, 0 < v j) : IsSinkhornScaling P K u v a b where
  scaling := hP
  marginals := hPm
  kernel_pos := hK
  left_pos i := hP.pos_left (fun j ↦ (hK i j).le) (fun j ↦ (hv j).le) ((hPm.1 i).symm ▸ ha i)
  right_pos := hv

/-! ## The theorems -/

/-- There is only one Sinkhorn scaling with given marginals. -/
theorem unique {P' : Matrix ι κ ℝ} (h : IsSinkhornScaling P K u v a b) (h' : IsSinkhornScaling P' K u' v' a b) : P = P' :=
  h.scaling.eq_of_hasMarginals h'.scaling h.kernel_pos h.left_pos h.right_pos h'.left_pos h'.right_pos h.marginals h'.marginals

/-- **The Sinkhorn–Knopp theorem**: a strictly positive `K` has a Sinkhorn scaling for any positive marginals of equal mass. -/
theorem exists_of_sum_eq (hK : ∀ i j, 0 < K i j) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hab : ∑ i, a i = ∑ j, b j) :
    ∃ P u v, IsSinkhornScaling P K u v a b := by
  obtain ⟨u, v, hu, hv, hrow, hcol⟩ := exists_sinkhorn_scaling hK ha hb hab
  exact ⟨fun i j ↦ u i * K i j * v j, u, v, fun _ _ ↦ rfl, ⟨hrow, hcol⟩, hK, hu, hv⟩

/-- It is the matrix with these marginals that is closest to `K` in relative entropy. -/
theorem relEntropy_le (h : IsSinkhornScaling P K u v a b) (hQ0 : ∀ i j, 0 ≤ Q i j) (hQ : HasMarginals Q a b) :
    relEntropy P K ≤ relEntropy Q K :=
  h.scaling.relEntropy_le h.kernel_pos h.left_pos h.right_pos h.marginals hQ0 hQ

/-- The factors of a Sinkhorn scaling are a fixed point of the iteration. -/
theorem sinkhornStep_eq [Nonempty κ] (h : IsSinkhornScaling P K u v a b) : K.sinkhornStep a b u = u :=
  h.scaling.sinkhornStep_eq h.marginals h.kernel_pos h.left_pos h.right_pos

theorem sinkhornUpdate_eq [Nonempty ι] (h : IsSinkhornScaling P K u v a b) : Kᵀ.sinkhornUpdate b u = v :=
  h.scaling.sinkhornUpdate_transpose_eq h.col_sum h.kernel_pos h.left_pos

theorem iterate_pos [Nonempty ι] [Nonempty κ] (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i) (n : ℕ) (i : ι) :
    0 < (K.sinkhornStep a b)^[n] u₀ i :=
  sinkhornStep_iterate_pos h.kernel_pos h.row_pos h.col_pos hu₀ n i

/-- One step of the iteration gives another Sinkhorn scaling of `K`, with the row sums `a` and its own column sums. -/
theorem sinkhornPlan [Nonempty ι] [Nonempty κ] (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i) :
    IsSinkhornScaling (K.sinkhornPlan a b u₀) K (K.sinkhornStep a b u₀) (Kᵀ.sinkhornUpdate b u₀) a
      (fun j ↦ ∑ i, K.sinkhornPlan a b u₀ i j) where
  scaling := isDiagonalScaling_sinkhornPlan K a b u₀
  marginals := ⟨sum_sinkhornPlan_apply h.kernel_pos a h.col_pos hu₀, fun _ ↦ rfl⟩
  kernel_pos := h.kernel_pos
  left_pos := sinkhornStep_pos h.kernel_pos h.row_pos h.col_pos hu₀
  right_pos := sinkhornUpdate_pos h.transpose.kernel_pos h.col_pos hu₀

omit [Fintype ι] in
private theorem dist_zero_left (x : ι → ℝ) : hilbertProjectiveDist 0 x = 0 := by simp [hilbertProjectiveDist_def]

private theorem step_zero [IsEmpty κ] (x : ι → ℝ) : K.sinkhornStep a b x = 0 := by
  funext i
  simp [sinkhornStep_def, sinkhornUpdate_apply, mulVec_apply_eq_sum]

omit [Fintype κ] in
private theorem update_zero [IsEmpty ι] (x : ι → ℝ) : Kᵀ.sinkhornUpdate b x = 0 := by
  funext j
  simp [sinkhornUpdate_apply, mulVec_apply_eq_sum]

/-- The row factors converge at the rate `tanh (Δ(K) / 4) ^ 2`. -/
theorem dist_sinkhornStep_iterate_le (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i) (n : ℕ) :
    hilbertProjectiveDist ((K.sinkhornStep a b)^[n] u₀) u ≤
      tanh (K.projectiveDiameter / 4) ^ (2 * n) * hilbertProjectiveDist u₀ u := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [hilbertProjectiveDist_def]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · cases n with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply', step_zero, dist_zero_left]
      exact mul_nonneg (pow_nonneg (tanh_projectiveDiameter_div_four_nonneg K) _) (hilbertProjectiveDist_nonneg u₀ u)
  have hd := hilbertProjectiveDist_sinkhornStep_iterate_le h.kernel_pos h.row_pos h.col_pos hu₀ h.left_pos n
  rwa [Function.iterate_fixed h.sinkhornStep_eq] at hd

/-- The column factors converge at the same rate. -/
theorem dist_sinkhornUpdate_iterate_le (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i) (n : ℕ) :
    hilbertProjectiveDist (Kᵀ.sinkhornUpdate b ((K.sinkhornStep a b)^[n] u₀)) v ≤
      tanh (K.projectiveDiameter / 4) ^ (2 * n + 1) * hilbertProjectiveDist u₀ u := by
  have ht := tanh_projectiveDiameter_div_four_nonneg K
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [update_zero, dist_zero_left]
    exact mul_nonneg (pow_nonneg ht _) (hilbertProjectiveDist_nonneg u₀ u)
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have h0 : hilbertProjectiveDist (Kᵀ.sinkhornUpdate b ((K.sinkhornStep a b)^[n] u₀)) v = 0 := by
      simp [hilbertProjectiveDist_def]
    rw [h0]
    exact mul_nonneg (pow_nonneg ht _) (hilbertProjectiveDist_nonneg u₀ u)
  have hcol := hilbertProjectiveDist_sinkhornUpdate_le h.transpose.kernel_pos b (h.iterate_pos hu₀ n) h.left_pos
  rw [projectiveDiameter_transpose, h.sinkhornUpdate_eq] at hcol
  have hrow := mul_le_mul_of_nonneg_left (h.dist_sinkhornStep_iterate_le hu₀ n) ht
  exact (hcol.trans hrow).trans_eq (by ring)

/-- The rate of the column factors does not depend on where the iteration starts. -/
theorem dist_sinkhornUpdate_iterate_le_mul_projectiveDiameter (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i)
    (n : ℕ) :
    hilbertProjectiveDist (Kᵀ.sinkhornUpdate b ((K.sinkhornStep a b)^[n] u₀)) v ≤
      tanh (K.projectiveDiameter / 4) ^ (2 * n) * K.projectiveDiameter := by
  have hr := mul_nonneg (pow_nonneg (tanh_projectiveDiameter_div_four_nonneg K) (2 * n)) (projectiveDiameter_nonneg K)
  rcases isEmpty_or_nonempty ι with hι | hι
  · rwa [update_zero, dist_zero_left]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simpa [hilbertProjectiveDist_def] using hr
  have hd := hilbertProjectiveDist_sinkhornUpdate_iterate_le_mul_projectiveDiameter h.kernel_pos h.row_pos h.col_pos hu₀
    h.left_pos n
  rwa [Function.iterate_fixed h.sinkhornStep_eq, h.sinkhornUpdate_eq] at hd

/-- The rate of the row factors does not depend on where the iteration starts. -/
theorem dist_sinkhornStep_iterate_succ_le_mul_projectiveDiameter (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i)
    (n : ℕ) :
    hilbertProjectiveDist ((K.sinkhornStep a b)^[n + 1] u₀) u ≤
      tanh (K.projectiveDiameter / 4) ^ (2 * n + 1) * K.projectiveDiameter := by
  have hr := mul_nonneg (pow_nonneg (tanh_projectiveDiameter_div_four_nonneg K) (2 * n + 1)) (projectiveDiameter_nonneg K)
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa [hilbertProjectiveDist_def] using hr
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rwa [Function.iterate_succ_apply', step_zero, dist_zero_left]
  have hd := hilbertProjectiveDist_sinkhornStep_iterate_succ_le_mul_projectiveDiameter h.kernel_pos h.row_pos h.col_pos hu₀
    h.left_pos n
  rwa [Function.iterate_fixed h.sinkhornStep_eq] at hd

/-- The plan after a step is at most `exp d` times the scaling, where `d` is the distance between the column factors. -/
theorem sinkhornPlan_apply_le (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i) (i : ι) (j : κ) :
    K.sinkhornPlan a b u₀ i j ≤ exp (hilbertProjectiveDist (Kᵀ.sinkhornUpdate b u₀) v) * P i j :=
  have : Nonempty ι := ⟨i⟩
  have : Nonempty κ := ⟨j⟩
  h.scaling.sinkhornPlan_apply_le_exp_mul h.kernel_pos (fun i ↦ (h.row_pos i).le) h.col_pos h.row_sum h.right_pos hu₀ i j

theorem le_sinkhornPlan_apply (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i) (i : ι) (j : κ) :
    P i j ≤ exp (hilbertProjectiveDist (Kᵀ.sinkhornUpdate b u₀) v) * K.sinkhornPlan a b u₀ i j :=
  have : Nonempty ι := ⟨i⟩
  h.scaling.le_exp_mul_sinkhornPlan_apply h.kernel_pos h.col_pos h.row_sum (fun i ↦ (h.left_pos i).le) h.right_pos hu₀ i j

theorem sinkhornPlan_iterate_apply_le (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i) (n : ℕ) (i : ι) (j : κ) :
    K.sinkhornPlan a b ((K.sinkhornStep a b)^[n] u₀) i j ≤
      exp (tanh (K.projectiveDiameter / 4) ^ (2 * n + 1) * hilbertProjectiveDist u₀ u) * P i j := by
  have : Nonempty ι := ⟨i⟩
  have : Nonempty κ := ⟨j⟩
  exact (h.sinkhornPlan_apply_le (h.iterate_pos hu₀ n) i j).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.2 (h.dist_sinkhornUpdate_iterate_le hu₀ n)) (h.pos i j).le)

theorem le_sinkhornPlan_iterate_apply (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i) (n : ℕ) (i : ι) (j : κ) :
    P i j ≤ exp (tanh (K.projectiveDiameter / 4) ^ (2 * n + 1) * hilbertProjectiveDist u₀ u) *
      K.sinkhornPlan a b ((K.sinkhornStep a b)^[n] u₀) i j := by
  have : Nonempty ι := ⟨i⟩
  have : Nonempty κ := ⟨j⟩
  exact (h.le_sinkhornPlan_apply (h.iterate_pos hu₀ n) i j).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.2 (h.dist_sinkhornUpdate_iterate_le hu₀ n))
      ((h.sinkhornPlan (h.iterate_pos hu₀ n)).pos i j).le)

theorem sinkhornPlan_iterate_apply_le_projectiveDiameter (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i) (n : ℕ)
    (i : ι) (j : κ) :
    K.sinkhornPlan a b ((K.sinkhornStep a b)^[n] u₀) i j ≤
      exp (tanh (K.projectiveDiameter / 4) ^ (2 * n) * K.projectiveDiameter) * P i j := by
  have : Nonempty ι := ⟨i⟩
  have : Nonempty κ := ⟨j⟩
  exact (h.sinkhornPlan_apply_le (h.iterate_pos hu₀ n) i j).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.2 (h.dist_sinkhornUpdate_iterate_le_mul_projectiveDiameter hu₀ n)) (h.pos i j).le)

theorem le_sinkhornPlan_iterate_apply_projectiveDiameter (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i) (n : ℕ)
    (i : ι) (j : κ) :
    P i j ≤ exp (tanh (K.projectiveDiameter / 4) ^ (2 * n) * K.projectiveDiameter) *
      K.sinkhornPlan a b ((K.sinkhornStep a b)^[n] u₀) i j := by
  have : Nonempty ι := ⟨i⟩
  have : Nonempty κ := ⟨j⟩
  exact (h.le_sinkhornPlan_apply (h.iterate_pos hu₀ n) i j).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.2 (h.dist_sinkhornUpdate_iterate_le_mul_projectiveDiameter hu₀ n))
      ((h.sinkhornPlan (h.iterate_pos hu₀ n)).pos i j).le)

theorem sum_sinkhornPlan_iterate_apply_le (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i) (n : ℕ) (j : κ) :
    ∑ i, K.sinkhornPlan a b ((K.sinkhornStep a b)^[n] u₀) i j ≤
      exp (tanh (K.projectiveDiameter / 4) ^ (2 * n + 1) * hilbertProjectiveDist u₀ u) * b j := by
  rw [← h.col_sum j, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ h.sinkhornPlan_iterate_apply_le hu₀ n i j

theorem le_sum_sinkhornPlan_iterate_apply (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i) (n : ℕ) (j : κ) :
    b j ≤ exp (tanh (K.projectiveDiameter / 4) ^ (2 * n + 1) * hilbertProjectiveDist u₀ u) *
      ∑ i, K.sinkhornPlan a b ((K.sinkhornStep a b)^[n] u₀) i j := by
  rw [← h.col_sum j, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ h.le_sinkhornPlan_iterate_apply hu₀ n i j

/-- **The Sinkhorn iteration converges to the Sinkhorn scaling**, from any positive start. -/
theorem tendsto_sinkhornPlan_iterate (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i) :
    Tendsto (fun n ↦ K.sinkhornPlan a b ((K.sinkhornStep a b)^[n] u₀)) atTop (𝓝 P) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ hκ.elim j
  exact Matrix.tendsto_sinkhornPlan_iterate h.kernel_pos h.row_pos h.scaling h.marginals h.right_pos hu₀

/-- The column sums after `n` steps are close to `b`. -/
theorem abs_sum_sinkhornPlan_iterate_apply_sub_le (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i) (n : ℕ) (j : κ) :
    |∑ i, K.sinkhornPlan a b ((K.sinkhornStep a b)^[n] u₀) i j - b j| ≤
      (exp (tanh (K.projectiveDiameter / 4) ^ (2 * n) * K.projectiveDiameter) - 1) * b j := by
  set E := exp (tanh (K.projectiveDiameter / 4) ^ (2 * n) * K.projectiveDiameter)
  have hb : 0 ≤ b j := h.col_sum j ▸ Finset.sum_nonneg fun i _ ↦ (h.pos i j).le
  have hup : ∑ i, K.sinkhornPlan a b ((K.sinkhornStep a b)^[n] u₀) i j ≤ E * b j := by
    rw [← h.col_sum j, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ h.sinkhornPlan_iterate_apply_le_projectiveDiameter hu₀ n i j
  have hlow : b j ≤ E * ∑ i, K.sinkhornPlan a b ((K.sinkhornStep a b)^[n] u₀) i j := by
    rw [← h.col_sum j, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ h.le_sinkhornPlan_iterate_apply_projectiveDiameter hu₀ n i j
  have hE : 0 < E := exp_pos _
  rw [abs_sub_le_iff]
  constructor
  · linarith
  · nlinarith [mul_nonneg hb (sq_nonneg (E - 1))]

theorem sum_abs_sum_sinkhornPlan_iterate_apply_sub_le (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i) (n : ℕ) :
    ∑ j, |∑ i, K.sinkhornPlan a b ((K.sinkhornStep a b)^[n] u₀) i j - b j| ≤
      (exp (tanh (K.projectiveDiameter / 4) ^ (2 * n) * K.projectiveDiameter) - 1) * ∑ j, b j := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ h.abs_sum_sinkhornPlan_iterate_apply_sub_le hu₀ n j

/-- The dual objective after `n` steps is close to the minimum of the relative entropy. -/
theorem relEntropy_sub_relEntropyDual_iterate_le (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i) (n : ℕ) :
    relEntropy P K - K.relEntropyDual a b
        (fun i ↦ log (K.sinkhornStep a b ((K.sinkhornStep a b)^[n] u₀) i))
        (fun j ↦ log (Kᵀ.sinkhornUpdate b ((K.sinkhornStep a b)^[n] u₀) j)) ≤
      (∑ i, a i) * (tanh (K.projectiveDiameter / 4) ^ (2 * n) * K.projectiveDiameter) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have ha : a = 0 := funext fun i ↦ by simp [← h.row_sum i]
    simp [relEntropy_def, relEntropyDual_def, ha]
  exact h.scaling.relEntropy_sub_relEntropyDual_iterate_le h.marginals h.kernel_pos h.row_pos h.right_pos hu₀ n

end IsSinkhornScaling

/-! ## The originals, with their statements unchanged -/

example : type_of% @Matrix.IsDiagonalScaling.hilbertProjectiveDist_sinkhornStep_iterate_le := by
  introv hP hPm hK ha hv hu₀
  apply (IsSinkhornScaling.of_row_pos hP hPm hK ha hv).dist_sinkhornStep_iterate_le hu₀

example : type_of% @Matrix.IsDiagonalScaling.hilbertProjectiveDist_sinkhornUpdate_iterate_le := by
  introv hP hPm hK ha hv hu₀
  apply (IsSinkhornScaling.of_row_pos hP hPm hK ha hv).dist_sinkhornUpdate_iterate_le hu₀

example : type_of% @Matrix.IsDiagonalScaling.hilbertProjectiveDist_sinkhornUpdate_iterate_le_mul_projectiveDiameter := by
  introv hP hPm hK ha hv hu₀
  apply (IsSinkhornScaling.of_row_pos hP hPm hK ha hv).dist_sinkhornUpdate_iterate_le_mul_projectiveDiameter hu₀

example : type_of% @Matrix.IsDiagonalScaling.hilbertProjectiveDist_sinkhornStep_iterate_succ_le_mul_projectiveDiameter := by
  introv hP hPm hK ha hv hu₀
  apply (IsSinkhornScaling.of_row_pos hP hPm hK ha hv).dist_sinkhornStep_iterate_succ_le_mul_projectiveDiameter hu₀

example : type_of% @Matrix.sinkhornPlan_iterate_apply_le_exp_mul := by
  introv hK ha hP hPm hv hu₀
  apply (IsSinkhornScaling.of_row_pos hP hPm hK ha hv).sinkhornPlan_iterate_apply_le hu₀

example : type_of% @Matrix.le_exp_mul_sinkhornPlan_iterate_apply := by
  introv hK ha hP hPm hv hu₀
  apply (IsSinkhornScaling.of_row_pos hP hPm hK ha hv).le_sinkhornPlan_iterate_apply hu₀

example : type_of% @Matrix.sinkhornPlan_iterate_apply_le_exp_mul_projectiveDiameter_mul := by
  introv hK ha hP hPm hv hu₀
  apply (IsSinkhornScaling.of_row_pos hP hPm hK ha hv).sinkhornPlan_iterate_apply_le_projectiveDiameter hu₀

example : type_of% @Matrix.le_exp_mul_projectiveDiameter_mul_sinkhornPlan_iterate_apply := by
  introv hK ha hP hPm hv hu₀
  apply (IsSinkhornScaling.of_row_pos hP hPm hK ha hv).le_sinkhornPlan_iterate_apply_projectiveDiameter hu₀

example : type_of% @Matrix.sum_sinkhornPlan_iterate_apply_le_exp_mul := by
  introv hK ha hP hPm hv hu₀
  apply (IsSinkhornScaling.of_row_pos hP hPm hK ha hv).sum_sinkhornPlan_iterate_apply_le hu₀

example : type_of% @Matrix.le_exp_mul_sum_sinkhornPlan_iterate_apply := by
  introv hK ha hP hPm hv hu₀
  apply (IsSinkhornScaling.of_row_pos hP hPm hK ha hv).le_sum_sinkhornPlan_iterate_apply hu₀

example : type_of% @Matrix.abs_sum_sinkhornPlan_iterate_apply_sub_le := by
  introv hK ha hP hPm hv hu₀
  apply (IsSinkhornScaling.of_row_pos hP hPm hK ha hv).abs_sum_sinkhornPlan_iterate_apply_sub_le hu₀

example : type_of% @Matrix.sum_abs_sum_sinkhornPlan_iterate_apply_sub_le := by
  introv hK ha hP hPm hv hu₀
  apply (IsSinkhornScaling.of_row_pos hP hPm hK ha hv).sum_abs_sum_sinkhornPlan_iterate_apply_sub_le hu₀

end Matrix
