/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.NumberTheory.ZetaValues`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH, there for `s = Finset.Ioc 0 n`) -/
theorem Real.sum_one_div_natCast_sq_le (s : Finset ℕ) :
    ∑ k ∈ s, (1 : ℝ) / k ^ 2 ≤ Real.pi ^ 2 / 6 := sum_le_hasSum _ (fun k _ => by positivity) hasSum_zeta_two

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Real.sq_pi_div_six_sub_one_div_natCast_le {n : ℕ} (hn : 0 < n) :
    Real.pi ^ 2 / 6 - 1 / n ≤ ∑ k ∈ Finset.Ioc 0 n, (1 : ℝ) / k ^ 2 := by
  have h1 : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) / k ^ 2 ≤ ∑ k ∈ Finset.Ioc 0 (max n N), (1 : ℝ) / k ^ 2 := fun N =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ((le_max_right n N).trans (Nat.le_succ _))) fun k _ _ =>
      by positivity).trans_eq
      (Finset.sum_subset (fun k hk => Finset.mem_range_succ_iff.2 (Finset.mem_Ioc.1 hk).2) fun k hk h0 => by
        rw [show k = 0 by simpa [Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)] using h0]; simp).symm
  have h2 : ∀ N : ℕ, ∑ k ∈ Finset.Ioc n (max n N), (1 : ℝ) / k ^ 2 ≤ 1 / n := fun N => by
    simpa [one_div] using (sum_Ioc_inv_sq_le_sub (α :=
      ℝ) hn.ne' (le_max_left n N)).trans (sub_le_self _ (by positivity : (0 : ℝ) ≤ (↑(max n N))⁻¹))
  have h3 : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) / k ^ 2 ≤ ∑ k ∈ Finset.Ioc 0 n, (1 : ℝ) / k ^ 2 + 1 / n := fun N =>
    ((h1 N).trans_eq (Finset.sum_Ioc_consecutive _ n.zero_le (le_max_left n N)).symm).trans (add_le_add le_rfl (h2 N))
  show Real.pi ^ 2 / 6 - 1 / n ≤ ∑ k ∈ Finset.Ioc 0 n, (1 : ℝ) / k ^ 2
  exact sub_le_iff_le_add.2 (le_of_tendsto' hasSum_zeta_two.tendsto_sum_nat h3)

end Paclib
