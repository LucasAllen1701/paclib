# Marks for the repeats inside proofs

The bar and how to read the marks are in [repeats.md](repeats.md) §4.

## Measure 5: what Claude sees in the 12 proofs

Written before the tool ran on them. In five of them no two steps have the same argument.

| | Proof | Steps with the same argument |
|---|---|---|
| 1 | `Finset.subgroup_strong_bound_right` (`Combinatorics.Additive.VerySmallDoubling`) | `hl`, `hr`: an intersection is one of its sides |
| 2 | `SzemerediRegularity.edgeDensity_chunk_not_uniform` | `Ul`, `Vl` |
| 3 | `Nat.Partrec.Code.fixed_point` | none |
| 4 | `Nat.prime_of_pow_sub_one_prime` | `h`, `h`: `a - 1` divides `a ^ n - 1` |
| 5 | `lintegral_exp_mul_sq_norm_le_mul` (`Probability.Distributions.Fernique`) | none |
| 6 | `FractionalIdeal.count_well_defined` | `h_J₁_ne_zero`, `h_J_ne_zero` |
| | | `h_a₁'`, `h_a'` |
| 7 | `IsDedekindDomain.exists_sup_span_eq` | none |
| 8 | `FractionalIdeal.isPrincipal.of_finite_maximals_of_inv` | none |
| 9 | `exists_hasStandardEtaleSurjectionOn_of_exists_adjoin_singleton_eq_top` | none |
| 10 | `exists_notMem_forall_ne_mem_and_adjoin_eq_top` | `φ`, `φ'` |
| | | `hsQ'`, `hsQ''` |
| 11 | `Valued.continuous_extension` | `l`, `r` |
| 12 | `Profinite.exists_locallyConstant` | `T2Space`, `CompactSpace` of the same objects, both named `this` |

The first version found 2 of these 9 groups: `h`, `h` in row 4, and `h_J₁_ne_zero`, `h_J_ne_zero` in row 6.

## Second run, measure 4: what Claude sees in 12 other proofs

Written before the second version ran on them. 20 groups.

| | Proof | Steps with the same argument |
|---|---|---|
| 1 | `isNilpotent_derivedSeries_of_traceForm_eq_zero_aux` (`Algebra.Lie.CartanCriterion`) | `h₁`, `h₂` |
| 2 | `not_differentiableWithinAt_of_deriv_tendsto_atTop_Ioi` | `this`, `this`: `Ioi a ∈ 𝓝 x` |
| 3 | `irrational_pi` | none |
| 4 | `recursion'` (`Analysis.Real.Pi.Irrational`) | `hfd`, `hu₁d`, `hv₁d`, `hu₂d`, `hv₂d` (all by `fun_prop`) |
| | | `hu₁_eval_one`, `hu₁_eval_neg_one` |
| | | `hv₁`, `hv₂` (with `sin` and `cos`) |
| 5 | `Rat.fract_inv_num_lt_num_of_pos` | none |
| 6 | `EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral` | `hf`, `hadd` |
| 7 | `mpullbackWithin_mlieBracketWithin_aux` (`Geometry.Manifold.VectorField.LieBracket`) | `A`, `A'` |
| | | `V'`, `W'` |
| 8 | `Submodule.LinearDisjoint.linearIndependent_mul_of_flat_left` | `h1`, `h2` (`rTensor` and `lTensor`) |
| 9 | `Besicovitch.TauPackage.color_lt` | `ha`, `hb` |
| | | `color_G`, `G_lt_last` |
| | | `I`, `I` |
| 10 | `trapezoidal_error_le_of_lt` | none |
| 11 | `ProbabilityTheory.Kernel.iIndepFun.indepFun_set` | `πSβ`, `πTβ` |
| | | `πS`, `πT` |
| | | `hπS_pi`, `hπT_pi` |
| | | `hπS_gen`, `hπT_gen` |
| | | `sets_s'`, `sets_t'` |
| | | `h_sets_s'_univ`, `h_sets_t'_univ` |
| | | `h_meas_s'`, `h_meas_t'` |
| | | `h_eq_inter_S`, `h_eq_inter_T` |
| 12 | `chevalley_mvPolynomial_mvPolynomial` | none |
