/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Analysis.Matrix.Normed`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Matrix in
/-- The dot product of two real vectors with `n` entries of absolute value at most `a` and `b`
respectively has absolute value at most `n a b`. (abc-lean: `Matrix.abs_dotProduct_le_card_mul`)
-/
theorem Matrix.abs_dotProduct_le_card_mul {ι R : Type*} [Fintype ι] [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    {u v : ι → R} (hu : ∀ i, |u i| ≤ a) (hv : ∀ i, |v i| ≤ b) :
    |u ⬝ᵥ v| ≤ Fintype.card ι * (a * b) := by
  have h_abs_mul_le (i : ι) : |u i * v i| ≤ a * b :=
    (abs_mul (u i) (v i)).trans_le (mul_le_mul (hu i) (hv i) (abs_nonneg _) ((abs_nonneg _).trans (hu i)))
  show |u ⬝ᵥ v| ≤ Fintype.card ι * (a * b)
  simpa [dotProduct] using (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h_abs_mul_le i)

/-- A linear combination of `n` vectors of norm at most `C` has norm at most `n C` times the sup
norm of its coefficients. (abc-lean: `norm_sum_smul_le_card_mul`) -/
theorem norm_sum_smul_le_card_mul {ι 𝕜 E : Type*} [Fintype ι] [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {v : ι → E} {C : ℝ} (hv : ∀ j, ‖v j‖ ≤ C)
    (t : ι → 𝕜) :
    ‖∑ j, t j • v j‖ ≤ Fintype.card ι * C * ‖t‖ :=
  calc ‖∑ j, t j • v j‖ ≤ ∑ _j : ι, C * ‖t‖ := norm_sum_le_of_le _ fun j _ => by
        grw [norm_smul, norm_le_pi_norm t j, hv j, mul_comm]
    _ = Fintype.card ι * C * ‖t‖ := by simp [mul_assoc]

end Paclib
