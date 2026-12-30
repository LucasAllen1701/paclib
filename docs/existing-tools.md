# The existing tools on all of paclib

2026-12-29. The tools that read a library and suggest something ran on all of paclib: 349 modules with 1,174 theorems, after the ring systems and the
first lemmas from the Stacks project had gone in. No tool was changed. This page says what each one found, what went into the library, and
where the tools fall short.

**Result.** 16 lemmas are now more general, there are five new ones, and six are out because each is a case of one theorem of Mathlib or Lean. Most of
this comes from the generalizer. The old statements are proved from the new ones in `CaseStudies/ExistingTools/OldStatements.lean`, which
is part of the build.

| Tool | What it read | What it found | What came of it |
|---|---|---|---|
| The generalizer, `paclib gen` ([generalize.md](generalize.md)) | 7,600 attempts, one for each constant of each theorem | 2,731 general statements, of which 33 need no new hypothesis and no new data | §1, and two of the new lemmas |
| The antiunifier ([antiunifier-runs.md](antiunifier-runs.md)) | 2,606 statements of theorems and steps | 18 repeats, which are the ones known before, and 32 families of near-misses, eight more than before | One new lemma, `RingSystem.chain_induction` (§2) |
| The bundle search ([bundles.md](bundles.md)) | 1,174 theorems and 1,468 steps | 15 sets of hypotheses in three or more theorems, one of them with three hypotheses | Nothing. None is worth a structure |
| `#family` ([bundles.md](bundles.md), §6) | 71 sets of hypotheses about two or more objects | 10 families | Two new lemmas (§2) |
| `paclib common` ([generalize.md](generalize.md)) | 40,207 definitions of Mathlib and paclib | 345 groups with one form. 15 of them have a definition of paclib in them, all from the code of its tools | Nothing: no mathematical definition of paclib has the form of one in Mathlib |
| `paclib review`: is a theorem a case of another one of paclib? | 1,174 theorems | 5 are, and all are meant to be; 3 ran out of time | Nothing |

## 1. More general lemmas

| Lemma | Before | Now |
|---|---|---|
| `Finset.card_filter_le_card_filter_of_le`, `Finset.card_filter_lt_lt_card_filter_lt`, `Finsupp.sum_single_one_apply` | counts and sums over all of a finite type | over any finite set |
| `exists_isCompl_finset_sup_of_isAtom` | atoms indexed by a finite type | by a finite set, and the complement comes from a part of that set |
| `Real.sum_one_div_natCast_sq_le` (was `Real.sum_Ioc_zero_one_div_sq_natCast_le`) | `∑ 1 / k ^ 2 ≤ π ^ 2 / 6` over `0 < k ≤ n` | over any finite set of natural numbers |
| `Submodule.exists_apply_ne_zero_of_mem_span` | linear maps | semilinear maps |
| `MultilinearMap.map_mem_of_mem_span` | multilinear maps on copies of one module | semilinear in each variable, on a family of modules |
| `ConvexOn.le_of_frequently_le_on_ray`, `ConvexOn.monotoneOn_of_frequently_le` (both were `…eventually_le…`) | over `ℝ`, with a bound at all points far out | over any ordered field, with a bound at points arbitrarily far out |
| `ConvexOn.eq_of_forall_le`, `ConvexOn.apply_add_eq_of_le_on_line` | over `ℝ` | over any ordered field |
| `Relation.Square.reflTransGen_left_of_reflTransGen` (was `…reflTransGen_of_reflTransGen`) | semi-confluence gives confluence | the runs of the second relation are any relation, and may lead to another type |
| `Matrix.mul_apply_mem`, `Matrix.mul_apply_eq_zero` | commutative rings | any semiring, also without unit and associativity |
| `Module.End.map_aeval` | modules over a commutative ring | over a commutative semiring |
| `Submodule.finrank_map_of_injective` | vector spaces | modules over any semiring |
| `RingSystem.chain_injective`, `RingSystem.chain_surjective`, `Equiv.swap_min_max`, `Set.IsPWO.of_finite_inter_Iic`, `Directed.exists_eq_iInf` | proved by themselves | the same statements, each proved in a line or two from a general lemma |

The first proof for convex functions went through a limit. Over an ordered field without a topology that is not possible, and the new proof only uses
the inequality at one point that is far enough out.

## 2. New lemmas

| Lemma | What it says | Found by |
|---|---|---|
| `RingSystem.chain_induction` | A property of maps that compositions keep holds for a chain if it holds for each map in it | The antiunifier: `chain_injective` and `chain_surjective` had the same proof |
| `Set.InjOn.iUnion_of_pairwise_disjoint_image` | A function is injective on the union of a family of sets if it is on each and their images are disjoint | `#family`, from the lemma for two sets |
| `AdaptedIntegrable.sum` | A finite sum of adapted, integrable processes is one | `#family`, from the lemma for two processes |
| `Set.isWF_iff_forall_inter_Iic` | A set is well-founded if and only if the part of it below each of its elements is | Reading what the generalizer wrote for `Set.IsPWO.of_finite_inter_Iic` |
| `Directed.exists_forall_le` | A family directed downwards in a well-founded order has a least member | Reading what the generalizer wrote for `Directed.exists_eq_iInf` |

## 3. Taken out

Each is a case of one theorem of Mathlib or Lean (SPEC §9.1). `exact?` had missed them. Most of them turned up in the list of theorems whose
proof rests on a single theorem, which `paclib decls` gives: 94 of the 1,174. The others on that list stay, because as far as we could see from reading
them, the step from that theorem takes more than filling in its variables.

| Lemma | Theorem |
|---|---|
| `Real.logb_two_mono` | `Real.logb_le_logb_of_le` |
| `Dioph.diophFn_const` | `Dioph.const_dioph` |
| `Finset.notMem_union_of_notMem_of_notMem` | `Finset.notMem_union` |
| `Fintype.card_pos_of_elem` | `Fintype.card_pos_iff` |
| `Fintype.sum_univ_le_card_mul` | `Finset.sum_le_card_nsmul` |
| `List.length_ite_le` | `iteInduction` |

## 4. Where the tools fall short

* **The generalizer does not weaken type classes.** It turns `ℝ` into a variable type and finds the classes that the proof needs, but it leaves a type alone that
  is a variable already. `Matrix.mul_apply_mem` was stated for commutative rings and needs only a semiring. The four lemmas of this kind in §1 were found by reading,
  so there are likely to be more. `scripts/gen/classes.py` has since found 80 (§6), and `#generalize d over R` now does it for a type variable `R` (§7).
* **It does not follow a chain of lemmas.** When a proof uses another lemma of paclib about `ℝ`, that lemma becomes a hypothesis of the general version, as it
  should for a lemma of Mathlib. For the four lemmas on convex functions, the first had to be generalized by hand before the others could follow.
* **It keeps the proof.** The first lemma on convex functions needed a new one, and so did `Set.IsPWO.of_finite_inter_Iic`.
* **It does not try numerals.** `Real.logb_two_mono` is about base 2 for no reason.
* **Most of what it prints is noise.** 1,271 of its 2,731 general statements have one new hypothesis and no new data, and nearly all of them say only which property of
  a constant the proof uses. The 33 without new hypotheses or data are worth reading first: 7 of the 16 lemmas that became more general are
  among them.
* **The antiunifier needs two equal statements.** Lemmas with the same proof and different statements show up only among the near-misses, and only if
  they differ in one name. `chain_injective` and `chain_surjective` did.
* **`paclib common` compares definitions as they are written.** Two that say the same thing in different ways are not found, so "nothing" above means nothing of
  the same form.

## 5. Running it again

With `OUT` a folder for results, and the library and the tool built. The first two take about ten minutes each with four cores.

```
export LEAN_PATH=$(lake env printenv LEAN_PATH)
.lake/build/bin/paclib gen --root Mathlib --out OUT/gen.jsonl MODULES
python3 scripts/au/a5/same_all.py --project . --exe .lake/build/bin/paclib --out OUT/same --jobs 2 --modules MODULES_FILE
python3 scripts/au/a5/cross.py --out OUT/cross.json paclib=OUT/same
python3 scripts/au/sources/near.py --out OUT/near.json --md OUT/near.md OUT/same
python3 scripts/bundles/run.py read --steps
python3 scripts/bundles/run.py families --min 2
.lake/build/bin/paclib common --out OUT/common.jsonl --jobs 2 --root Mathlib --root Paclib Mathlib Paclib
python3 scripts/gen/classes.py try OUT/classes --jobs 9 FILES   # 50 minutes with nine jobs
python3 scripts/gen/classes.py check                            # after changing statements
python3 scripts/gen/classes.py find OUT/find --jobs 6           # §7, two and a half minutes
.lake/build/bin/paclib review --out OUT/case.jsonl --todo OUT/todo MODULES   # a line `paclib NAME` in OUT/todo for each theorem
```

## 6. The second run

Later on 2026-12-29, after the 52 lemmas on finite groups ([cfsg.md](cfsg.md)). The tools had 360 modules with 1,236 theorems to read.

**Result.** 86 lemmas are more general, four are out and seven are new. Most of it comes from trying weaker type classes, which the generalizer does not do (§4).

| Tool | What it read | What it found | What came of it |
|---|---|---|---|
| `scripts/gen/classes.py try`, new | 360 files | Weaker classes in 55 files | 80 more general lemmas, in 48 files |
| The generalizer | 7,954 attempts | 2,858 general statements, of which 24 need no new hypothesis and no new data | Two lemmas are out |
| The antiunifier | 2,820 statements of theorems and steps | 21 repeats and 29 families of near-misses | Nothing. The three new repeats are steps that call one Mathlib lemma each |
| The bundle search | 1,230 theorems and 1,603 steps | 18 sets of hypotheses in three or more theorems, one of them with three hypotheses | Nothing |
| `#family` | 86 sets of hypotheses about two or more objects | 11 families | Nothing new |
| `paclib common` | 40,383 definitions of Mathlib and paclib | 392 groups with one form. 17 of them have a definition of paclib in them, all from the code of its tools | Nothing |
| `paclib review`: is a theorem a case of another one of paclib? | 1,228 theorems, after the changes | 5 are, the same as before; 8 ran out of time | Nothing |
| Reading the lemmas on groups | 52 theorems | Finiteness and other hypotheses that are not needed | 6 more general lemmas, seven new ones, and two are out |

**Weaker classes.** The script replaces a class by a weaker one and asks Lean whether the file still compiles, for one class at a time. Some examples:

| Lemma | Before | Now |
|---|---|---|
| `AlgHom.exists_comp_eq_of_forall_mem_range` | algebras that are rings | that are semirings |
| `Polynomial.Bivariate.coeff_equivMvPolynomial` and four more on two variables | commutative rings | commutative semirings |
| `Matrix.isNilpotent_of_mulVec_mem` | commutative rings | any semiring |
| `Subfield.countable_closure` | fields | division rings |
| `Valuation.lt_of_mem_span` and two more | valuations on commutative rings | on any ring |
| `LinearIndependent.card_mul_finrank_le` | an extension of fields | a field and any algebra over it that is a ring |
| `MulAction.finite_orbit_pi` | actions of groups | of monoids |
| `ContinuousLinearMap.det_restrictScalars_real` | finite dimension | any dimension |
| `Nat.cast_le_mul_cast_div_add_one` and nine more on `Nat.cast` | linear orders | partial orders |

A person has to read what it finds:

* **It can change what a statement means.** In `(0 : K) < m / n` for natural numbers `m` and `n`, Lean divides in `ℕ` as soon as `K` has no division. The file compiled, and
  the lemma was another one. `classes.py check` proves every old statement from its new form, and it would have caught this. It cannot do so for
  `exists_isConj_of_ncard_le_sum_index`, whose new form has a hypothesis in the place of a type class. That one is proved in `OldStatements.lean`.
* **It can say nothing new.** An additive monoid with an action of a ring is a group. Changes like this in six files were left out, with a few where the new class is one that
  nobody would look for.

**The lemmas on groups.** Wielandt's theorem, that the join of two subnormal subgroups is subnormal, held for finite groups. It now needs only that the subnormal subgroups satisfy the ascending chain
condition. Two of its helper lemmas follow from it and are out. `Subgroup.IsSubnormal.sup_of_le_normalizer` needs no finiteness at all. The lemmas on
Sylow subgroups, on elements of order `p` in the centre and on primitive actions have weaker hypotheses too.

**Out.** `Subgroup.isSubnormal_iSup_of_forall_le`, `Subgroup.isSubnormal_sup_of_forall_ne_top`, `HasSum.of_eq` and `MeasureTheory.integral_congr`. The generalizer showed that
the last two hold for any function in the place of the sum or the integral, so they are cases of `Eq.subst` and `congrArg`.

**Does Mathlib have the 11 lemmas on which `exact?` ran out of time?** No. `exact?` has one budget for all of its candidates, and a few on suprema use it up. With ten times the budget the first two
still ran out, after 18 minutes each. Giving each candidate its own small budget took a minute or two for each lemma, with 6,500 to 7,300 candidates.
For ten of the lemmas at most 25 candidates used up their own budget, and for `Subgroup.iSup_conj_smul_sup`, with a smaller budget to finish at all, it was 487, nearly all of them rules of logic and equality such as `Iff.rfl`.
We read their names, and none of them states the lemma. Nor did the search find anything for the nine other lemmas of this run on which `exact?` ran out of time. As a test, the same search finds `Subgroup.relIndex_sup_right`
and `Subgroup.inf_normalizer_le_normalizer_sup` when it looks for their statements. This would be a good change to `paclib review`.

## 7. Weaker classes, read from the proof

2026-12-30. The first point of §4 was that the generalizer leaves a type alone that is a variable already. §6 worked around it by changing the text and compiling again, which took
50 minutes. The generalizer can now do it itself (`Paclib/Tactic/Gen/Classes.lean`): it treats the type variable and its classes as constants, as it does with `ℝ`, and goes down from the classes that
the theorem has, one step at a time, for as long as the proof still works.

```lean
#generalize Paclib.Matrix.rank_le_card_of_eq_zero over K
-- Field became Semifield.
```

**Run again on 2026-12-30.** Of 807 type variables in 553 theorems, none can have weaker classes. On 9, in 7 theorems, the tool ran out of its time limit, so nothing is known about those.

**What remains in paclib.** `classes.py find` read 707 type variables with a class of algebra, order or norm, in 513 theorems. Three lemmas can have weaker assumptions:

| Lemma | Now | Enough |
|---|---|---|
| `IntermediateField.algHom_ext_of_adjoin_eq_top` | the target is a ring | a semiring |
| `Matrix.rank_le_card_of_eq_zero` | fields | semifields |
| `summable_div_pow` | normed fields | normed division rings |

They were changed in the next run (§8). For 16 more type variables the classes can be weaker only with a new hypothesis, which `find` does not list. Seven type variables, in five
theorems, ran out of time.

**How much does it miss?** We ran it on the 58 files as they were before §6, where the answers are known. Of the 78 theorems whose statement §6 changed it finds 58. The other 20:

| Why | Theorems |
|---|---|
| The proof goes through a lemma for the stronger class. For weaker classes the same text makes Lean find another way, but `find` sees only the first | 13 |
| The proof uses another lemma of paclib that needs weaker assumptions first | 6 |
| Out of time | 1 |

It also finds two that §6 changed in a `variable` line. So the gap is much smaller than it was, and not closed: `find` reads the one proof that is there, and `try` lets Lean look for the proof again.
`find` is quick enough to run after every batch of new lemmas, and `try` finds more on the new files alone.

## 8. The third run

Later on 2026-12-30, after the 39 lemmas from gln ([gln.md](gln.md)). The tools had 363 modules with 1,273 theorems to read.

**Result.** 14 lemmas have weaker assumptions, 5 of them also have a shorter statement, and there is one new lemma and two new definitions. No lemma is out.

| Tool | What it read | What it found | What came of it |
|---|---|---|---|
| `classes.py find` | 808 type variables in 552 theorems | Before the run, the three lemmas of §7. In the run, 8 type variables in 4 theorems, all from gln | The three of §7, and `MonoidHom.map_ker_of_comp_eq` |
| The generalizer | 8,700 attempts on 1,270 theorems | 3,167 general statements, of which 24 need no new hypothesis and no new data | The theorems on Herbrand quotients hold for all groups |
| The bundle search | 1,267 theorems and 1,707 steps | 26 sets of hypotheses in three or more theorems, one of them with twelve hypotheses | Five theorems take short exact sequences as arguments |
| `#family` | 107 sets of hypotheses about two or more objects | 14 families | Nothing new |
| The antiunifier | 2,961 statements of theorems and steps | 21 repeats and 29 families of near-misses | Nothing new |
| `paclib common` | 40,435 definitions of Mathlib and paclib | 393 groups with one form. 18 of them have a definition of paclib in them, all from the code of its tools | Nothing |
| `paclib review`: is a theorem a case of another one of paclib? | 1,268 theorems, after the changes | 5 are, the same as before; 10 ran out of time | Nothing |

The review check then reported that `Subgroup.relIndex_map_mul_relIndex_comap` no longer used one of its hypotheses, so that one is gone too.

**Herbrand quotients for all groups.** The main theorem of the gln batch, `GroupExtension.relIndex_range_ker_mul`, was about commutative groups. For two of its steps the generalizer wrote a version with any
subgroup in the place of `e.range` or `d.ker`. So the steps are facts about three subgroups, and stated like that they do not need commutative groups. What is left is one place where a subgroup has to be normal, and there it is the
kernel of a homomorphism. The theorem and seven others now hold for all groups, or for all groups with a normal range. The tool did not see this by itself: it pointed at the steps, and the new proof was written by hand.

**Short exact sequences.** Five theorems shared the same twelve hypotheses: that two sequences of groups are short exact (three each), that the homomorphisms between them commute with the sequences (four), and that two
compositions are trivial (two). Mathlib's structure `GroupExtension` is one short exact sequence, so the first six are now two arguments. `MonoidHom.toGroupExtension` and `Subgroup.toGroupExtension` make the sequence of
a homomorphism and that of a normal subgroup. This is the first structure that paclib uses because of the bundle search.

The old statements are proved from the new ones in `CaseStudies/ExistingTools/OldStatements.lean`, or by `classes.py check` where only a type class changed.

**Where the tools fall short**

* **The bundle search did not find `GroupExtension`.** It looks for a structure that has the whole set of hypotheses, and this one has a quarter of them, twice. It should also look for structures that cover a part.
* **A weaker type class can say nothing new.** `find` reported that the outer groups in the short exact sequences need not be commutative. They are subgroups and quotients of commutative groups, so they are commutative anyway.
