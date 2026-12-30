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
