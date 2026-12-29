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
  so there are likely to be more.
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
.lake/build/bin/paclib review --out OUT/case.jsonl --todo OUT/todo MODULES   # a line `paclib NAME` in OUT/todo for each theorem
```
