# The antiunifier on paclib and on Tau Ceti

2026-12-28. SPEC §9.6 proposed to run the antiunifier (§7) on all of paclib, and on the repositories that paclib's lemmas come from.
This page has the first run of both. The second is on [Tau Ceti](tau-ceti-abc-lean.md) (Apache 2.0, commit d91980b, Lean 4.36.0).

**Result.**

* paclib repeats little: 19 statements among 1,104 theorems and 1,370 steps. One theorem was in two files, and two steps proved a lemma that paclib
  has. All three are fixed. The rest are left as they are (§1).
* Tau Ceti gave 24 lemmas for paclib (§3).
* Less repeats inside Tau Ceti's proofs than SPEC §9.6 expected. In the 444 files that we read, 172 statements occur at least twice in the
  H-form copy, and 40 of these are proved again at some length (§2).
* The antiunifier missed equal statements for three reasons, which are fixed: a variable explicit in one and implicit in the other, type classes in
  another order, and instances that Lean found another way (§4).
* The near-misses are in [a list of their own](antiunifier-near-misses.md) (§5).
* A second run on paclib, on 2026-12-29 with 349 files, found no new repeats and one general lemma among the near-misses
  ([existing-tools.md](existing-tools.md)). The list of near-misses is from that run. A third run, with the lemmas on finite groups, found nothing new.

## 1. paclib

All 332 files, within and across files. What was found, and what happened to it:

| Statement | Places | What happened |
|---|---|---|
| `Nat.pow_le_two_pow_mul` | a theorem in two files, with the same name | One of them is taken out. The [review check](review-check.md) now stops a pull request that does this. Lean itself says nothing when the statements agree |
| `((1 : Fin n) : ℕ) = 1` for `2 ≤ n` | a theorem and a step | The step now calls `Fin.val_one_of_two_le` |
| `Fin.castAdd n i ≠ Fin.natAdd m j` | a theorem and a step | The step now calls `Fin.castAdd_ne_natAdd` |
| Two more | a theorem and a step | The step called the theorem already |
| Five | a step of a lemma, and of the additive version that `to_additive` writes | Nothing to do. The proof is in the file once |
| Nine | short facts, such as `0 < p` for a prime `p` | Each is one or two lemmas of Mathlib. They stay steps |

## 2. Tau Ceti

The checkout has 444 files: the basic folders that paclib takes lemmas from, and what they import. It is about 1.5% of Tau Ceti's 30,000 files, so
**this says nothing about its advanced parts**, where long proofs may repeat more.

The antiunifier compares theorems and steps. Few of the original proofs have steps, so we also put a copy of the files in H-form. The tool did
1,098 of the 1,267 proofs that were not in H-form.

| | Originals | Copy in H-form |
|---|---|---|
| Theorems | 3,326 | 3,325 |
| Steps | 2,455 | 4,844 |
| Statements that occur at least twice | 148 | 172 |

125 statements are in both columns, so 195 repeat in all. How the 172 in the copy repeat:

| | Only Mathlib's notions | With Tau Ceti's own definitions |
|---|---|---|
| Really proved again, in different proofs | 35 | 12 |
| Repeated within one proof | 35 | 3 |
| A theorem, and steps that call it | 16 | 17 |
| Short proofs only (term size up to 60) | 44 | 10 |

Seven of the 35 are a step of a lemma and of the additive version that `to_additive` writes, so the proof is in the file once. That leaves 28 and 12.

## 3. What went into paclib

24 lemmas, each in general form and at the place of the Mathlib module that it belongs to. The docstring says where Tau Ceti has it.

| Lemma | Where |
|---|---|
| `Units.mul_inv_cancel_comm_assoc` | `Algebra/Group/Units/Basic` |
| `pow_sub_one_nonneg` | `Algebra/Order/Ring/Defs` |
| `Int.two_mul_mul_sub_one_ediv_two` | `Algebra/Ring/Int/Parity` |
| `Real.one_sub_div_le_log_sub_log`, `Real.mul_sq_log_sub_log_le` | `Analysis/SpecialFunctions/Log/Basic` |
| `Real.exists_pos_pow_eq` | `Analysis/SpecialFunctions/Pow/Real` |
| `ENNReal.inv_toReal_le_inv_toReal`, `ENNReal.inv_toReal_le_one`, `ENNReal.ofReal_mul_add_ofReal_mul`, `ENNReal.le_of_inv_le_add` | `Basic/ENNReal/Inv` |
| `Finset.orderEmbOfFin_orderIsoOfFin_symm` | `Data/Finset/Sort` |
| `Fintype.one_le_cast_card` | `Data/Fintype/Card` |
| `Matrix.isIdempotentElem_of_mul_eq` | `Data/Matrix/Mul` |
| `Multiset.sum_countP_add_countP_eq_card` | `Data/Multiset/Count` |
| `pow_eq_neg_one_of_orderOf_eq` | `GroupTheory/OrderOfElement` |
| `Equiv.Perm.swap_mul_pow_apply_of_lt`, `Equiv.Perm.swap_mul_pow_apply_eq`, `Equiv.Perm.sameCycle_swap_mul_of_not_sameCycle` | `GroupTheory/Perm/Cycle/Basic` |
| `Equiv.Perm.parts_partition_eq_cycleType_iff` | `GroupTheory/Perm/Cycle/Type` |
| `Matrix.SpecialLinearGroup.mem_center_fin_two_iff` | `LinearAlgebra/Matrix/SpecialLinearGroup` |
| `Setoid.measurableSingletonClass_quotient` | `MeasureTheory/MeasurableSpace/Constructions` |
| `Finpartition.mem_part_of_part_eq_part` | `Order/Partition/Finpartition` |
| `isMeagre_sdiff_of_eventuallyEq_residual` | `Topology/Baire/BaireMeasurable` |
| `IsDiscrete.sdiff_mem_nhdsWithin_sdiff` | `Topology/DiscreteSubset` |

Two of them, `Equiv.Perm.swap_mul_pow_apply_of_lt` and `Equiv.Perm.swap_mul_pow_apply_eq`, do not repeat. The proof of the lemma after them needs them.

`Paclib/Data/ENNReal/Real.lean` moved to `Paclib/Basic/ENNReal/Real.lean`, because Mathlib has moved its own file there.

**What stayed out of the statements that repeat.**

* `exact?` proves these from Mathlib: `(Fintype.card α : R) ≠ 0`, and `ZMod.unitsMap hd r = ZMod.unitOfCoprime p hp` from the equality of the values.
* One or two lemmas of Mathlib prove them: most of the 44 with short proofs, `-1 < tanh x < 1`, `0 ≤ 1 - t` for `t ∈ [0, 1]`, and others of this kind.
* paclib has them already: `Finpartition.IsEquipartition.card_parts_mul_sup_card_lt`, `Fin.prod_univ_eq_prod_castLE_mul`, `Finset.card_filter_lt_orderEmbOfFin` and
  other lemmas of the first two batches.
* They serve one proof: the exponents of `TauCeti.exists_inv_eq_of_inv_lt_inv_add`, which has the same argument twice, and the sums over
  rectangles in `Data/Finsupp/OrderedCoupling/Uniqueness`.
* The 42 about Tau Ceti's own definitions wait for a decision about those definitions (SPEC §9.1).

## 4. What the antiunifier misses

**Fixed: explicit and implicit variables.** `∀ (x : α), …` and `∀ {x : α}, …` had different keys, so that equal statements in different files
did not match. The key now leaves this out. On the copy, the number of repeated statements went from 167 to 172, and on the originals from 144 to 148. The review check still
sees the difference when it asks whether a lemma has changed, because it matters to whoever uses the lemma.

**Fixed: the order of type classes, and instances found another way.** `[Fintype ι] [Fintype κ]` and `[Fintype κ] [Fintype ι]` did not match.
Neither did two statements when one has the order of `ℕ` from its lattice and the other from its linear order. The two orders are equal by
definition, and the statements print the same. Type classes are now sorted as hypotheses are, and an instance is left out of the key when Lean
finds it by itself. Any other instance stays in the key, so statements about two topologies on one type still differ (SPEC §7).
`scripts/au/SameExamples.lean` has the examples that CI checks.

The runs with the new key:

* **paclib:** nothing new. The same 18 statements repeat in 333 files.
* **Tau Ceti's originals:** no match is lost. Five times, two groups of the same statement are now one, and four statements that were not matched
  are. So 147 statements repeat, where 148 did. The families under "the same text, but not matched" went from 14 to 6.
* **paclib's lemmas and their originals:** of the 391 lemmas that are credited to one in Tau Ceti, 386 have its key, where 363 had it. The other
  five differ in what they say (such as `s = t` and `t = s`), or have a proof written into the statement that was found another way.

The copy in H-form was not read again, so its numbers on this page, and the list of near-misses, are from before this change.

**Not fixed.** A step whose statement begins with `∀ i, …` does not match one that has `i` as a variable already. Three of the 6 families that are left are
of this kind.

## 5. Near-misses

`scripts/au/sources/near.py` lists statements that differ in one constant, relation, operation, type or name. Nothing is generalized from them
(SPEC §7). The whole list is in [antiunifier-near-misses.md](antiunifier-near-misses.md).

| What differs | paclib (2026-12-29) | Tau Ceti |
|---|---|---|
| A number | 1 | 4 |
| A relation, such as `≤` and `<` | 6 | 30 |
| An operation | 7 | 11 |
| A type, such as `ℕ` and `ℤ` | 1 | 5 |
| Another name | 14 | 84 |
| Nothing in the text (§4) | 0 | 21 |
| **Families** | **29** | **155** |

What we saw when reading them:

* **Most are a partner lemma that should be there**, such as `≤` and `<` for an order embedding, or `+` and `-` for a linear map.
* **In some, one statement is the other with a weaker hypothesis**, usually the two cases of one proof: `a ∈ s` and `a ∉ s`, or `0 < z * w` and `0 ≤ z * w`.
* **A few could become one lemma.** The steps of `TauCeti.Int.emod_eight_eq_five_iff_exists_eq_mod_eight_eq_five_mul_sq` go through the residues modulo 8
  one by one. This is the kind of thing that connecting the antiunifier with the generalization tools (§9.4) would be for.
  `paclib join` is that connection: see [join.md](join.md).

## 6. Running it again

The checkout has to be built. With `COPY` a new folder and `OUT` a folder for results:

```
lake build paclib Lemmas
python3 scripts/au/sources/strip.py ~/corpora/tauceti COPY TauCeti
export LEAN_PATH=$HOME/corpora/tauceti/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)
bash scripts/au/sources/hform.sh COPY OUT/hform 2 FILES
python3 scripts/au/a5/same_all.py --project ~/corpora/tauceti --source-root COPY --exe .lake/build/bin/paclib --out OUT/same --jobs 2 --modules MODULES
python3 scripts/au/a5/same_all.py --project . --exe .lake/build/bin/paclib --out OUT/paclib --jobs 2 --modules PACLIB_MODULES
python3 scripts/au/a5/cross.py --out OUT/cross.json tauceti=OUT/same paclib=OUT/paclib
python3 scripts/au/sources/report.py OUT/cross.json --project tauceti --other paclib
python3 scripts/au/sources/near.py --out OUT/near.json --md OUT/near.md OUT/same
```

With two jobs, putting the copy in H-form takes about an hour and reading it about 20 minutes. Do not rebuild the tool while it runs. Both
steps go on where they stopped.
