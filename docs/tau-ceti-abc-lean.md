# Tau Ceti and abc-lean

Rows 4 and 5 of [corpora.md](corpora.md) §1 are [Tau Ceti](https://github.com/TauCetiProject/TauCeti) (tag `v4.36.0`, commit `d91980b`) and
[abc-lean](https://github.com/lsernau/abc-lean) (commit `6b1a33c`). Both are under the Apache 2.0 licence and on paclib's versions of Lean and
Mathlib. This page says what paclib took from them, how it was chosen, and what is left. It covers basic lemmas only. No
definition was taken, and the main results are not touched. There are two batches so far, both of 2026-12-28: sections 2 and 3 are about the
first, whose numbers are in this table, and section 4 is about the second. Section 5 is about 24 lemmas that Tau Ceti proves more than once.

| | Tau Ceti | abc-lean |
|---|---|---|
| Built on the test machine | the basic folders and what they import | the basic folders of `src/Lib` and what they import (233 modules) |
| Part read | `Order`, `Logic`, `SetTheory`, and in `Data` the folders on finite sets and types, multisets, sets, options, sums and vectors | all of these folders: groups, topology, linear and commutative algebra, polynomials, fields, analysis, computability |
| Candidates read | 580 | 1,011 |
| Compared with Mathlib and paclib | 191 | 195 |
| **In paclib** | **189**, and the additive form of 4 of them | **185**, and one older lemma made more general |

A lemma was a candidate if it is public and its statement mentions only Lean and Mathlib. The headers of the files name the two projects, and
each docstring gives the original name.

## 1. Credit

Tau Ceti's files say "Copyright (c) 2026 The Tau Ceti contributors". abc-lean's `NOTICE` says "Copyright 2026 Anthropic, PBC", and that
abc-lean is a rewriting of the Lean proof in the
[release of Alpöge et al.](https://math.mit.edu/~drew/alpoge-anon-claude/), with that release's proofs as a guide.

abc-lean's `ATTRIBUTION.md` also says that some of its declarations adapt Mathlib (copyright the Mathlib authors, Apache 2.0). Ten of those are
among the lemmas here: `IsCompact.exists_le_minimal`, `IsCompact.eventually_forall_mem`, `AlternatingMap.map_sum_smul_eq_det_smul`,
`Matrix.det_mul_eq_sum`, `MultilinearMap.map_mem_of_mem_span`, `Matrix.charpoly_eq_X_pow_of_isNilpotent`, `Submodule.mem_span_range_pow_iff`,
`MvPolynomial.totalDegree_pderiv_lt`, `MvPolynomial.aeval_optionElim` and `ENNReal.tsum_pi_prod` (abc-lean's names).

## 2. How the lemmas were chosen

We read all candidates, put the ones worth having in general form (SPEC §9.1), and ran `exact?` on them, first with Mathlib and then with
paclib.

**General form.** Both projects already state most of their basic lemmas generally. About 35 hold more widely here than there. The larger changes:

| Lemma | There | Here |
|---|---|---|
| `Multiset.countP_le_eq_count_add_countP_lt`, `Multiset.eq_of_countP_le_eq_countP_le` | multisets of natural numbers | a partial order, a linear order |
| `Set.Countable.range_map₂` | the minimum of two functions | any operation on two functions |
| `apply_min_apply_max` | two lemmas, for `min` and for `max` | any commutative operation |
| `Finset.sum_Icc_const_pow_card_sub_card` | `(-1) ^ (#u - #s)` in a ring | `c ^ (#u - #s)` in a commutative semiring |
| `Matrix.PosDef.fromBlocks_zero`, `Matrix.PosSemidef.fromBlocks_zero`, `Matrix.PosSemidef.blockDiagonal` | real matrices | matrices over any ordered star ring |
| `Matrix.abs_dotProduct_le_card_mul` | real vectors | any ordered ring |
| `le_of_forall_nat_mul_le_add` | real numbers | any Archimedean ordered ring |
| `Rat.sign_cast` | real numbers | any ordered field |
| `AnalyticAt.fderiv_apply`, `Matrix.analyticAt_det` | `ℝ` and `ℂ` | any nontrivially normed field |
| `MvPolynomial.isOpen_eval_ne_zero` | `ℝ` and `ℂ` | any Hausdorff topological semiring |
| `pi_norm_le_sum` | functions to one normed group | a normed group for each index |

The others replace a field by a division ring, a commutative ring by a semiring, or a type in the lowest universe by any type.

**Two older lemmas.** `Nat.exists_mem_Icc_eq` is the discrete intermediate value theorem for a sequence in any order with
successors. `Int.exists_mem_Icc_eq` from the last batch keeps its statement, and its proof is now one line.
`Submodule.finrank_map_add_finrank_inf_ker` was already in paclib from crypto-notes, over a field. abc-lean has the same lemma under the same
name over any division ring, so the older one now has that statement and abc-lean's proof.

**Names.** The naming tool gives the names. It was overruled for 232 of the 378 lemmas (with
the additive forms): 83 of its names say too little, 92 read as a different or a false statement, 52 go against a habit of Mathlib, and 5 would
break the match with a partner lemma. The pull request lists them.

**Proofs.** The proofs are adapted from the originals and are in H-form. All of them use only Lean's three standard axioms.

| H-form | Tau Ceti | abc-lean |
|---|---|---|
| Proofs looked at | 185 | 165 |
| Not in H-form after they were adapted | 98 | 60 |
| Finished by the tool | 88 | 60 |
| Written by hand | 10 | 0 |
| Shortened by hand after the tool | 8 | 6 |
| Proofs in which steps got better names by hand | 13 | 11 |

The tool failed on the 10 for these reasons: a name was unknown after a case split, a `let` was built inside the proof, Lean printed a statement
in a form that it can't read back, `generalize` made a statement that is not type correct, or an induction hypothesis became too general.

## 3. What is not in paclib

**Proved by `exact?` from Mathlib.**

| Lemma | Proof |
|---|---|
| Tau Ceti `Option.map_unattach` | `Option.map_subtype` |
| abc-lean `Sum.exists_fun_iff_exists_elim`, `Sum.forall_fun_iff_forall_elim` | `Sum.exists_sum`, `Sum.forall_sum` |
| abc-lean `TopologicalSpace.NonemptyCompacts.mem_sup` | true by definition |

On 30 of the lemmas that are in paclib `exact?` ran out of time, which counts as not proved. The pull request lists them too.

**Cases of one Mathlib theorem.** Tau Ceti's `Set.mem_uIoo` (`Set.uIoo_eq_union`), and abc-lean's `AddChar.map_sum_eq_prod` and `DualNumber.fst_prod` (`map_prod`),
`OnePoint.card_eq` (`Fintype.card_option`), `OnePoint.sum_eq_apply_infty_add_sum` (`Fintype.sum_option`) and `MeasureTheory.eLpNorm_two_sq` (`eLpNorm_nnreal_pow_eq_lintegral`).

**Already there.** abc-lean's `Finset.sum_eq_sum_card_lt` is Tau Ceti's `Multiset.sum_eq_sum_range_countP_lt` for the values of a function, and that one is in paclib now.

Most of the candidates that were read and not compared say something about one special situation, or are a step of a longer proof.

**Left for later**, because each rests on a longer development or needs a decision:

* Tau Ceti: the descriptive set theory in `SetTheory/Descriptive` (266 lemmas and its own definitions), and the folders of `Data` that were not
  read yet. `Fin`, `Nat` and `Finsupp` are the second batch (§4). `ZMod`, `List`, `Int`, `Matrix`, `EReal`, `ENNReal`, `Rat` and smaller ones are left.
  Together with `Algebra`, `GroupTheory`, `Topology` and the rest of the folders that are built already, about 710 candidates are waiting.
* abc-lean: lemmas that rest on its own definitions, among them `Matrix.minpoly_map`, `MvPolynomial.totalDegree_aeval_le_mul`,
  `totalDegree_det_le` and `IsHomogeneous.aeval_smul_eq_pow_mul`. The folder `src/Definitions` has not been read for paclib.

## 4. Second batch: Tau Ceti's `Fin`, `Nat` and `Finsupp`

This batch covers the folders `Data/Fin`, `Data/Nat` and `Data/Finsupp` of Tau Ceti, at the same commit and chosen in the same way.

| | `Fin` | `Nat` | `Finsupp` | Together |
|---|---|---|---|---|
| Candidates read | 156 | 121 | 82 | 359 |
| Compared with Mathlib and paclib | | | | 220 |
| **In paclib** | | | | **198**, the additive form of 6 of them, and one helper lemma |

The helper is `Finset.eq_zero_of_notMem_of_mem_piAntidiag`, from Tau Ceti's `Algebra/Order/Antidiag/Pi`. The lemmas are in 51 files, 36 of them
new, each at the path of the Mathlib module that the lemma belongs to. That is why some of them are under `Algebra`, `Order` or `GroupTheory`.

**General form.** Tau Ceti states nearly all of these generally. We changed four and dropped variables that some others did not use:

| Lemma | There | Here |
|---|---|---|
| `Fin.prod_univ_three_rotate` | a sum over `Fin 3` | a product in a commutative monoid, with the sum as its additive form |
| `StrictMono.exists_strictMono_nat_extension` | two versions | only the stronger one |
| `Fin.Iic_union_Ici_union_iUnion_Icc_castSucc_succ` | the whole line on the left | the whole line on the right, as in Mathlib's lemmas of this kind |
| `Monotone.notMem_Ioo_castSucc_succ` | in the namespace `TauCeti`, the function is explicit | in the namespace of its hypothesis, the function is implicit |

**Names.** The naming tool was overruled for 139 of the 205 names (with the additive forms and the helper): 79 of its names say too
little, 49 go against a habit of Mathlib or have a shorter form, 6 would break the match with a partner lemma, and 5 read as a
different or a false statement. The pull request lists them.

**Proofs.** They are adapted from the originals, are in H-form and use only Lean's three standard axioms.

| H-form | Proofs |
|---|---|
| Not in H-form after they were adapted | 115 |
| Finished by the tool | 103 |
| Of these, left as the tool wrote them | 29 |
| Of these, steps got better names by hand | 32 |
| Of these, changed by hand to be shorter or easier to read | 42 |
| Written by hand | 12 |

The tool failed on the 12 for these reasons: a name was unknown after a case split or an `obtain` (4), a tactic rewrites a hypothesis and the
tool did not take it apart (3), `generalize` made a statement that is not type correct (2), a rewrite did not work outside its place (1), an induction
hypothesis became too general (1), or a bullet kept several tactics (1). Many of the 42 had a chain of steps that each rewrite one hypothesis, where one direct step is enough.

In a case or a bullet, the `exact` only applies a step, a hypothesis or a lemma to things that have names already. A fact that it would build on the
spot has its own `have`. 23 proofs were changed for this during the review of the pull request, and 14 of them are among the 42 only for that reason.

**Not in paclib.**

* `exact?` proves these from Mathlib: `Fin.val_succAbove`, `Tuple.range_comp_sort`, `Fin.finRotate_symm_zero`, `Fin.last_ne_zero` and
  `Fin.init_contractNth_castSucc`.
* These are cases of one or two Mathlib lemmas, or `decide` proves them: `Fin.partialProd_last_eq_mul_tail`, `Fin.partialProd_last_eq_init_mul`,
  `Fin.coe_finRotate_of_add_one_lt`, `Fin.castSucc_last_add_one`, `TauCeti.nonempty_sigmaFinEquiv`, `TauCeti.eq_add_one_or_eq_add_two_fin_three` and
  `Finsupp.prod_pow_sumElim`.
* These serve one special purpose: `TauCeti.exists_foldl_eq_of_parent`, `Nat.sum_Icc_choose_mul_pow_le`,
  `Nat.six_pow_mul_factorial_le_factorial_two_mul_add_one` and `Nat.factorial_succ_sq_le_four_pow_mul_factorial_two_mul`.
* paclib has these already: `Fin.update_append_castAdd`, `Fin.update_append_natAdd`, and `TauCeti.sub_one_ne_self`, which is
  `Fin.sub_one_ne_left` here.
* These three rest on Tau Ceti's theorem of alternatives and wait for it: `MonomialOrder.exists_pos_weight_lt` and the two lemmas after it.

The other 139 of the 359 were left out at the first reading. On 13 of the lemmas that are in paclib
`exact?` ran out of time, which counts as not proved. The pull request lists them.

## 5. What repeats inside Tau Ceti

On 2026-12-28 the antiunifier read the 444 files of the checkout, in the original and as a copy in H-form. 24 more lemmas came from that. They are
in general form too. [The antiunifier on paclib and on Tau Ceti](antiunifier-runs.md) lists them and says what stayed out.

## 6. What is next in these two

* Tau Ceti's other basic folders, in the same way: `ZMod`, `List`, `Int`, `Matrix`, `ENNReal` and smaller ones in `Data`, then `Algebra`.
* The definitions of both. SPEC §9.1 leaves open where such definitions would go.
