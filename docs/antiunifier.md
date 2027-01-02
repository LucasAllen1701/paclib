# The antiunifier

The antiunifier finds statements that are the same up to renaming variables, in the theorems of a project and in the steps of their proofs. Each repeated statement can then
be proved once, as a lemma. What counts as the same is in [SPEC §7](../SPEC.md#7-when-two-statements-are-the-same). In short: the order of the variables counts, and the order of the hypotheses does not, nor which variables are
implicit, nor how Lean found an instance.

## What it should do

Set by the project owner on 2026-12-24, and changed on 2026-12-27 to put H-form before length:

> Determine whether two statements are equal up to relabeling variables. If they are the same, factor them out, and take a proof in H-form.

In practice:

1. Take every theorem in a file, and every step of its H-form proofs as a closed statement ([SPEC §3](../SPEC.md#3-vocabulary)).
2. Group the statements that are the same up to relabeling variables. This works within one file and across the files of a run.
3. Turn each group into one lemma, with a proof from the group that is in H-form, the shortest if there are several (or the next one, if that one does not compile). If one of the statements is already a
   theorem, use that theorem. The scripts still choose by length alone. In a file that is in H-form this rarely matters, because the proof of a step has no steps of its own.
4. Give the lemma the [naming tool](naming.md)'s first suggestion that is not taken, and put it where [SPEC §9.1](../SPEC.md#91-what-goes-in) says. A person or Claude then checks the name. If a suggested name
   already belongs to a theorem with the same statement, no lemma is made and the members call that theorem.
5. Replace each place in the group with a use of the lemma, and check the file ([SPEC §10.1](../SPEC.md#101-the-gate)).

**There are no quality filters.** A lemma is not dropped for being easy, short, or a restatement of something simple ([SPEC §2](../SPEC.md#2-philosophy)).

**There is no generalization here.** Statements that differ in a constant do not match, such as `2 ∣ 4` and `3 ∣ 9`. Neither do two lemmas that differ only in `≤` and `<`, nor twin lemmas about, say, left and right. `scripts/au/sources/near.py` lists such pairs for a person to
read, and [join](join.md) looks for one general lemma that covers them.

**What works, and what doesn't yet.** Finding the repeats works on any project that paclib's Lean can read. Since 2027-01-02 [`scripts/au/factor.py`](factor.md)
turns them into lemmas and calls, in any project. Before that, this was only done on the files of the experiments A3 and A4, and for paclib and Tau Ceti a person or Claude read the list and wrote the lemmas.

## Using it

From the root of paclib, with `OUT` a new folder:

```sh
lake exe cache get
lake build paclib Lemmas
python3 scripts/au/a5/same_all.py --project . --exe .lake/build/bin/paclib --out OUT/same --jobs 2 --globs Paclib/GroupTheory
python3 scripts/au/a5/cross.py --out OUT/cross.json paclib=OUT/same                      # match within and across files
python3 scripts/au/sources/report.py OUT/cross.json --project paclib --print again       # the statements that are proved more than once
python3 scripts/au/sources/near.py --out OUT/near.json --md OUT/near.md OUT/same         # the near-misses
```

`--globs` takes folders, and `--modules FILE` a list of modules, one on each line. The 25 files of `Paclib/GroupTheory` take about a minute, and all of paclib about ten minutes with
four cores. `same_all.py` goes on where it stopped and does not read a module again that is already in `OUT/same`, so use a new folder after changing the library.

`report.py` sorts the repeats into four kinds, and `--print` shows one of them:

| Kind | What it means |
|---|---|
| `again` | The statement is really proved more than once. These are the candidates for a lemma |
| `theorem` | One of them is a theorem, and the others are steps that call it |
| `inside` | All of them are steps of one proof |
| `short` | All of the proofs are short |

**Put the proofs into H-form first**, with the [H-formalizer](h-formalizer.md). The antiunifier compares steps, and a proof without steps has none. In Tau Ceti the number of steps went from 2,455 to 4,844 that way.

**Another project** has to be built, on paclib's version of Lean. [antiunifier-runs.md](antiunifier-runs.md) §6 has the commands for Tau Ceti, and [A5.md](A5.md) §1 says how to run the tool on another version.

### From a repeat to a lemma

[`factor.py`](factor.md) writes the lemma and the calls by itself. What it writes is a draft, and for a lemma that goes into paclib these steps are still to be done:

1. Leave it out if Mathlib proves it, or if it is a case of one Mathlib theorem ([exact-rule.md](exact-rule.md)).
2. Put the statement in general form, give it the name of the [naming tool](naming.md), and place it by SPEC §9.1.
3. Call it at each place that proved it again.
4. Run the review check ([review-check.md](review-check.md)).

## How it works

`lake exe paclib same` reads a file and writes each theorem and each step as a closed statement with a *key*. The key is made from the statement as Lean has it, after everything that does not count has been
taken out: names of variables, the order of the hypotheses and of the type classes, whether a variable is explicit, and how Lean found an instance. So two statements are the same exactly when their keys
are equal, and matching many files is only a comparison of keys. The [review check](review-check.md) uses the same key to see whether paclib has a lemma already.

| | |
|---|---|
| `Paclib/Tactic/AU/Same.lean`, run by `lake exe paclib same` | The statements of one file, with a key that is the same for equal statements |
| `scripts/au/a5/same_all.py`, `scripts/au/a5/cross.py` | Many files, and the matching |
| `scripts/au/sources/` | The report, the near-misses, and what is needed to read another project |
| `scripts/au/factor.py`, `Paclib/Tactic/Factor.lean` | Factoring out, in any project ([factor.md](factor.md)) |
| `scripts/au/same.py`, `scripts/au/a4/cross.py` | Factoring out, on the files of A3 and A4 |
| `scripts/au/SameExamples.lean` | Examples that CI checks |

The other files in `Paclib/Tactic/AU/` and `scripts/au/` belong to A1 and A2.

## How it is tested

**In CI.** `scripts/au/SameExamples.lean` has pairs of statements that must get the same key, and pairs that must not. `scripts/au/factor-test/run.py` tests the whole way from a repeat to a lemma in a small
project of two files ([factor.md](factor.md)).

**What is measured.** Of the groups of repeated statements found, the share that is factored out, with a reason for each one that isn't, and the number of new lemmas and of places that use them. The runs below had no bar.

**Within one file** (milestone A3, 2026-12-24, [A1.md](A1.md) §12):

| | Development files | Test files |
|---|---|---|
| Files that pass the gate ([SPEC §10.1](../SPEC.md#101-the-gate)) | 7 of 7 | 28 of 28 |
| Groups of the same statement | 199 | 220 |
| Factored out | 161 (81%), and 13 more already were | 146 (66%) |
| New lemmas | 86 | 104 |
| Existing theorems now used instead | 75 | 42 |
| Places that now use a shared lemma | 310 | 296 |

The test files are the 28 that A2 had already been run on, so they were not unseen. Most of the test groups that were not factored out failed because the lemma, or a use of it, did not compile (57 of 74). These are concentrated in two files, Imo 2014 P6 and Imo 2020 P4.

**Across files, with names** (milestone A4, 2026-12-25, [A4.md](A4.md)). Run on 13 files of Tao's measure theory companion (chapters 1.1 to 1.3), each importing the one before:

| | Within one file | Across files |
|---|---|---|
| Files that pass the gate ([SPEC §10.1](../SPEC.md#101-the-gate)) | 13 of 13 | |
| Groups of the same statement (members) | 246 (594) | 22 (64) |
| Factored out | 210 (85%) | 18 (82%) |
| New lemmas: in the library, after a definition, before the first member | 51, 24, 106 | 2, 2, 3 |
| Existing theorems now used instead (of them in Lean or Mathlib) | 29 (3) | 11 (1) |
| Places that now use a shared lemma | 477 | 46 |

The web does reach between files, but thinly: 22 of 268 groups. Half of them are facts of chapter 1.1 that chapter 1.2 proves again, and in 10 of the 18 the later file had re-proved an earlier file's theorem. The library lemmas were staged in `scripts/au/a4/library`. 13 of the 53 are in paclib now, in general form, and Mathlib covers the others ([exact-rule](exact-rule.md)).

**All runs so far**

| Where | What | |
|---|---|---|
| Within one file, 28 test files (A3) | 146 of 220 groups factored out, all files compile | [A1.md](A1.md) §12 |
| Across 13 files of one book (A4) | 228 of 268 groups factored out, 18 of the 22 that span files | [A4.md](A4.md) |
| The VP ≠ VNP and ETH projects (A5) | 341 statements that `exact?` does not prove, which led to about 150 lemmas | [A5.md](A5.md), [A5-library.md](A5-library.md) |
| 444 files of Tau Ceti | 24 lemmas | [antiunifier-runs.md](antiunifier-runs.md) |
| All of paclib, four times so far | Little repeats: about 20 statements, most of them short facts | [antiunifier-runs.md](antiunifier-runs.md), [existing-tools.md](existing-tools.md) |

## What it can't do yet

- **Statements that differ in more than names.** Two earlier versions, A1 and A2, tried this, and found 1 of 22 and 1 of 23 of the lemmas that a careful person would write ([A1.md](A1.md) §5, §11).
- **Two halves of one proof** that are the same with two maps swapped. [`#repeats`](repeats.md) looks for those.
- **A step that begins with `∀ i, …`** does not match one that has `i` as a variable already.

## What the earlier versions taught us

Two earlier versions tried to do more. **A1** turned differing constants into variables and tried to recover the lemmas a careful person would write. **A2** was narrowed to merging repeated arguments, but still turned constants into variables.

| | A1 (2026-12-22) | A2 (2026-12-24) |
|---|---|---|
| Files | 23, and Euclid–Euler | 28 held-out files |
| Hand-written target lemmas found | 1 of 22 | 1 of 23 |
| Lemmas kept | 13 | 12 |
| Lemmas the owner would keep | 12 of 13 | 12 of 12 |
| Every file compiles, statements unchanged | yes | yes |
| Verdict against its bar | FAIL | FAIL |

- **What the tool produced was good. It produced too little.**
- **Generalizing is the hard part.** Turning constants into variables gives a lemma that needs the right hypotheses and a new proof. In 10 of A2's 22 misses, the tool had matched the right places, but its lemma was filtered out or could not be proved.
- **The filters worked against the point of the library.** They dropped lemmas for being easy.
- **Tuning did not carry over.** A2 found 6 of the 10 lemmas it was tuned on, and 1 of 23 on new files.

On the same 28 files, where A2 kept 12 lemmas, A3 made 104.
