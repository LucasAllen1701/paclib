# The antiunifier

The antiunifier finds statements that are the same up to renaming variables, in the theorems of a project and in the steps of their proofs. Each repeated statement can then
be proved once, as a lemma. What counts as the same is in [SPEC §7](../SPEC.md). In short: the order of the variables counts, and the order of the hypotheses does not, nor which variables are
implicit, nor how Lean found an instance.

It does not turn constants into variables. `2 ∣ 4` and `3 ∣ 9` do not match, and neither do two lemmas that differ only in `≤` and `<`. A second script lists such near-misses for a person to read, and
[`paclib join`](join.md) looks for one general lemma that covers them.

**What works, and what doesn't yet.** Finding the repeats works on any project that paclib's Lean can read. Since 2027-01-02 [`scripts/au/factor.py`](factor.md)
turns them into lemmas and calls, in any project. Before that, this was only done on the files of the experiments A3 and A4, and for paclib and Tau Ceti a person or Claude read the list and wrote the lemmas.

## Finding repeats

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

## From a repeat to a lemma

[`factor.py`](factor.md) writes the lemma and the calls by itself. What it writes is a draft, and for a lemma that goes into paclib these steps are still to be done:

1. Leave it out if Mathlib proves it, or if it is a case of one Mathlib theorem ([exact-rule.md](exact-rule.md)).
2. Put the statement in general form, give it the name of the [naming tool](naming.md), and place it by SPEC §9.1.
3. Call it at each place that proved it again.
4. Run the review check (SPEC §9.6).

## What it has found

| Where | What | |
|---|---|---|
| Within one file, 28 test files (A3) | 146 of 220 groups factored out, all files compile | [A1.md](A1.md) §12 |
| Across 13 files of one book (A4) | 228 of 268 groups factored out, 18 of the 22 that span files | [A4.md](A4.md) |
| The VP ≠ VNP and ETH projects (A5) | 341 statements that `exact?` does not prove, which led to about 150 lemmas | [A5.md](A5.md), [A5-library.md](A5-library.md) |
| 444 files of Tau Ceti | 24 lemmas | [antiunifier-runs.md](antiunifier-runs.md) |
| All of paclib, four times so far | Little repeats: about 20 statements, most of them short facts | [antiunifier-runs.md](antiunifier-runs.md), [existing-tools.md](existing-tools.md) |

## What it can't do

- **Statements that differ in more than names.** Two earlier versions, A1 and A2, tried this, and found 1 of 22 and 1 of 23 of the lemmas that a careful person would write ([A1.md](A1.md) §5, §11).
- **Two halves of one proof** that are the same with two maps swapped (SPEC §8.4).
- **A step that begins with `∀ i, …`** does not match one that has `i` as a variable already.

## The code

| | |
|---|---|
| `Paclib/Tactic/AU/Same.lean`, run by `lake exe paclib same` | The statements of one file, with a key that is the same for equal statements |
| `scripts/au/a5/same_all.py`, `scripts/au/a5/cross.py` | Many files, and the matching |
| `scripts/au/sources/` | The report, the near-misses, and what is needed to read another project |
| `scripts/au/factor.py`, `Paclib/Tactic/Factor.lean` | Factoring out, in any project ([factor.md](factor.md)) |
| `scripts/au/same.py`, `scripts/au/a4/cross.py` | Factoring out, on the files of A3 and A4 |
| `scripts/au/SameExamples.lean` | Examples that CI checks |

The other files in `Paclib/Tactic/AU/` and `scripts/au/` belong to A1 and A2.
