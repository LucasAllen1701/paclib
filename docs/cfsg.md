# The classification of finite simple groups

Row 14 of [corpora.md](corpora.md) §1 is AxiomMath's formalization of the classification of finite simple groups
([AxiomMath/CFSG](https://github.com/AxiomMath/CFSG), commit `a41915e`). This page says what paclib took from it, how it was chosen, and what is
left. There is one small batch so far, of 2026-12-29: normalizers, commutators, subnormal subgroups and `p`-groups. No definition was taken.

| | First batch |
|---|---|
| Lemmas adapted from CFSG | 41 |
| Helper lemmas of paclib's own | 11 |
| **In paclib** | **52**, in 16 files, 13 of them new |

## 1. Credit

CFSG is under the Apache 2.0 licence, as paclib is. The files used here have no copyright header, and the repository has no `NOTICE` file. The headers of
paclib's files name the repository and the commit, and each docstring gives the original name, without `CFSG.` in front. Nothing was taken from
`CFSG/ThirdParty`, which has code of other projects.

## 2. How the lemmas were chosen

The repository has 42.7 million lines, so only six folders were fetched: `GroupTheory`, `GroupActions`, `Algebra`, `Foundations`, `LinearAlgebra` and
`Combinatorics` (1,923 files). 452 of the files need only Mathlib and each other. The lemmas come from about 25 short files in `GroupTheory` and
`GroupActions`, and those that lead to one another came first. In the [graph](graph.md) 37 of the 52 are linked to another lemma.

CFSG is on Lean 4.37.0 and paclib on 4.36.0, so the lemmas were adapted and proved again in paclib. **CFSG itself was not built.** That its proofs are complete
is what its README says; for the 52 lemmas it does not matter, because paclib has its own proofs.

The largest piece is a theorem of Wielandt: two subnormal subgroups of a finite group generate a subnormal subgroup (`Subgroup.IsSubnormal.sup`), and so does any number of them. It now holds for every group without an infinite ascending chain of subnormal subgroups.
Other results are a form of Nakayama's lemma for nilpotent groups, the three subgroups lemma modulo a normal subgroup, Dedekind's modular law for a subgroup
that normalizes another, and that a nontrivial normal subgroup of a primitive group is transitive.

**General form.** The larger changes:

| Lemma | There | Here |
|---|---|---|
| `Subgroup.isSolvable_sup` | a solvable subgroup and a 2-group in a finite group | two solvable subgroups of any group |
| `Subgroup.le_of_le_sup_of_coprime` | a `p`-subgroup of a finite group | any subgroup whose order is prime to that of `C`, in any group |
| `Subgroup.exists_mem_iff_commutatorElement_mem` | one lemma and two definitions, written three times | one statement for a set `S` that covers all three |
| `Subgroup.sup_inf_of_le_normalizer` | the normalizer of `H` | any subgroup that contains `H` |
| `Subgroup.le_of_le_sup_commutator` | `K ≤ H` | no such condition; the proof uses the line above |
| `Group.IsPerfect.commutator_le_of_commutator_commutator_le` | a solvable subgroup between | no solvable subgroup, but `K` has to be normal |
| `Subgroup.comap_le_iff_le_map`, `Subgroup.comap_iSup_of_injective` | the inclusion of a subgroup | any homomorphism, with a condition on the kernel or the range |
| `Sylow.mem_iff_exists_pow_eq_one` | one direction, finite groups | both directions, any group |
| `IsPGroup.closure_of_map_of_ker_le_center` | the quotient by the center | any homomorphism with a central kernel |
| `Subgroup.IsSubnormal.sup`, `Subgroup.isSubnormal_iSup` | finite groups | groups without an infinite ascending chain of subnormal subgroups |
| `Sylow.exists_le_of_not_dvd_index` | finite groups | any group |
| `IsPGroup.exists_mem_orderOf_eq_mem_center` | finite `p`-groups | any `p`-group, with a finite normal subgroup |
| `exists_isConj_of_ncard_le_sum_index` | finite groups | any group, with a finite set |
| `MulAction.isPretransitive_of_normal` | primitive actions | quasiprimitive actions |
| `eq_of_pow_eq_pow_of_inv_mul_mem` | `u ^ r = 1` and `v ^ r = 1` | `u ^ r = v ^ r` |

**Later the same day** the tools ran on paclib with these lemmas ([existing-tools.md](existing-tools.md), §6). The last five rows of the table above are from then. The
new proof of Wielandt's theorem does not follow CFSG's: it goes up a chain from one of the subgroups to the whole group, and it needs neither an induction over groups nor
two of the helper lemmas, which are out. `centralizer_sup` and `centralizer_iSup` have the names that Mathlib uses for subalgebras, with `coe`.

**Proofs.** All 52 are in H-form. They were written that way by hand, so this batch says nothing about the H-form tool.

**Names.** This was the first batch for the naming tool of 2026-12-29. It was overruled for 31 of the 52, two of them wrongly ([naming.md](naming.md)). The pull request lists them.

## 3. What is not in paclib

**Cases of one Mathlib theorem.**

| CFSG | Mathlib |
|---|---|
| `exists_nontrivial_fixed_point_of_isPGroup_two` | `IsPGroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point`, for the fixed point 1 |
| `SteinbergBK.prime_fixed_point_free_coprime` | the same |
| `HuppertProduct.le_normalizer_sup` | `Subgroup.inf_normalizer_le_normalizer_sup` |
| `ncard_conjugatesOf_mul_card_centralizer` | `Subgroup.card_mul_index`, with `Subgroup.index_centralizer_eq_ncard` |

**Definitions.** `HuppertProduct.mho` (the subgroup that the `n`-th powers generate), `WielandtProduct.normalizerConj` (Mathlib has `Subgroup.normalizerMonoidHom`),
`commutatorCentralizerIn` and `commMemSubgroup`.

**Left for later.** `exists_isSubnormal_minimal`, `commutator_le_of_isPerfect_of_le` in its original form, `sup_inf_sup_le_of_commutator_le`, and the lemmas on subgroups of index 2.

## 4. What is next

* the other small files of `GroupTheory`: coprime actions, Burnside's normal complement, fixed-point-free automorphisms
* `GroupActions/StabilizerFactorization` and the exchange condition for Coxeter groups
* graphs of small girth in `Combinatorics`, and matrices and representations in `LinearAlgebra`
