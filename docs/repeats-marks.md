# Marks for the repeats inside proofs

The bar and how to read the marks are in [repeats.md](repeats.md) §4 and §6.

## First run, measures 3 and 4

Real, 6 of the 30 lemmas:

| Proof | Steps |
|---|---|
| `Pell.eq_pow_of_pell` | `tm`, `this` |
| `InnerProductGeometry.angle_eq_angle_add_angle_iff` | `hnneg₁`, `hnneg₂`, `hnneg₃` |
| `Pell.matiyasevic` | `this`, `this` |
| `FractionalIdeal.count_mul` | `ha_ne_zero`, `ha'_ne_zero` |
| `Orientation.oangle_eq_two_zsmul_oangle_sub_of_norm_eq` | `hy`, `hz` |
| `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg` | `h_right_f`, `h_right_g` |

Two could go either way and count as failures: `hdf'`, `hdg'` in `deriv.lhopital_zero_atTop`, and `A'`, `B'` in
`intervalIntegral.measure_integral_sub_integral_sub_linear_isLittleO_of_tendsto_ae`.

The other 22 are in the source twice, but a lemma would save little or nothing, mostly because each time is one short call.

Constructions, 0 of 7: each is one call of a definition.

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

The second version found 2 of these 20 groups: `ha`, `hb` and `I`, `I` in row 9. After the fixes it finds 6. The other four are in row 11: `hπS_pi`, `hπS_gen`, `h_meas_s'`, `h_eq_inter_S` and their partners.

## Second run, measure 3

| Proof | Steps | Worth it | Why |
|---|---|---|---|
| `Real.Hurwitz.IsFarey.isGoodApprox_or` | `H1`, `H1'`, `H1'` | yes | `hqs_pos`, `hA` and `hB` are not needed any more |
| `PeriodPair.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept` | `hl₁`, `hl₁` | yes | the same three lines twice |
| `VectorField.leibniz_identity_mlieBracketWithin_apply` | `this`, `this`, `this` | yes | the same long step three times |
| `VectorField.leibniz_identity_mlieBracketWithin_apply` | `J1U`, `J1V`, `J1W` | no | each is one call already, only the statements are long |
| `multiplicity_eq_zero_of_coprime` | `da`, `db` | yes | `ha` and `hb` are not needed any more |
| `Real.Lr_le_Lp_mul_Lq_tsum_of_nonneg` | `hf'`, `hg'` | no | each is one short call |

Found only after the fixes:

| Proof | Steps | Worth it | Why |
|---|---|---|---|
| `Rat.AbsoluteValue.equiv_real_of_unbounded` | `hfm`, `hfn` | yes | the same rewriting, with side goals proved in two ways |
| `ProbabilityTheory.Kernel.iIndepFun.indepFun_set` | `hπS_pi`, `hπT_pi` | yes | the same two lines twice |
| `ProbabilityTheory.Kernel.iIndepFun.indepFun_set` | `h_eq_inter_S`, `h_eq_inter_T` | yes | the same five lines twice |
| `ProbabilityTheory.Kernel.iIndepFun.indepFun_finset₀` | `this`, `this` | yes | the same three lines twice |
