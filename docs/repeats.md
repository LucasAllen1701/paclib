# Repeated parts inside one proof

2026-12-30. The other tools compare theorems, or steps of different proofs. `#repeats` and `paclib repeats` look inside one proof.

It began with the proof of `MonoidHom.relIndex_range_ker_mul_of_finite_ker` (`Paclib/GroupTheory/GroupExtension/Basic.lean`), in which six `have`s and four `let`s look alike.
The project owner asked whether they can be generalized, and whether our generalizer finds that by itself. Yes, they can be generalized, and no, the generalizer does not find it: it looks at one
theorem and asks what its statement can do without. `#repeats` does find it (§6).

## 1. What it should do

In one proof, find

- **facts that it proves more than once**, with one lemma that proves them all. The kernel checks the lemma at each place, and the proof has to get clearly shorter with it;
- **`let`s that are one construction**;
- **two halves** that are the same with some variables swapped.

It only reports. [`factor.py`](factor.md) writes the lemmas and the calls into the file, but not the constructions.

## 2. Using it

In a file:

```lean
import Paclib.Tactic
import Paclib.GroupTheory.GroupExtension.Basic
#repeats Paclib.MonoidHom.relIndex_range_ker_mul_of_finite_ker
```

For many built modules:

```
lake exe paclib repeats --out out.jsonl --seconds 60 Paclib.GroupTheory.Index
python3 scripts/gen/repeats.py show out.jsonl --kind facts
```

It reports four things:

* **One lemma for** some steps: a statement that proves at least two of them, checked by the kernel at each place, where the calls together have at least 8 words less than the proofs in the source.
  "Nothing needs" lists steps that are not used any more afterwards.
* **The same fact each time, but a lemma would save little.**
* **One construction for** some `let`s, and definitions of Mathlib that look like it. These are only near. Nobody has checked that they are equal.
* **Two halves**: a swap of variables that takes some steps to others, and the hypotheses that have no partner.

## 3. How it works

1. It reads the `have`s and `let`s from the proof term. A tactic can copy steps, so a name counts at most as often as the source writes it.
2. It turns each step into a closed statement in two ways: with the steps before it as hypotheses, or with their proofs inside.
3. It tries each statement on every other step by unification. Hypotheses are filled from what is in scope, or from proofs inside that step, such as `h.symm`. The kernel checks the result.
4. For `let`s it takes the common form of two and tries it on the others. The form has to have at least three definitions in it.
5. The pairs that it found give the swap, if one map of the variables fits them all.

A proof gets at most 20 seconds.

## 4. How it is tested

**In CI.** `scripts/gen/RepeatsExamples.lean` has small proofs and the one of §6, and Lean fails on the file if the report for one of them changes.

**On files not seen before**, twice, each time with a bar that was written down first. What it reports is there, but lemmas worth adding are rare, and it misses most of the repeats that a reader sees. It missed both bars:

| | Files | Lemmas | Worth it | Repeats that Claude saw by reading and it reports | |
|---|---|---|---|---|---|
| First version (§7, §8) | 120 of Mathlib | 33 | 6 of 30 (bar 23) | 2 of 9 (bar 5) | **FAIL** |
| Second version (§9, §10) | 120 others | 6 (bar 8) | 4 of 6 (bar 5) | 2 of 20 (bar 8) | **FAIL** |
| The same files, after two bugs were fixed | | 10 | 8 of 10 | 6 of 20 | no pass: the fixes came after reading these files |

## 5. What it can't do yet

* Lemmas inside one proof that are worth adding are rare: 10 in 6,328 proofs of Mathlib. On paclib it reads 1,274 proofs and finds 8 lemmas in 5 of them, 1 construction, and 4 proofs with two halves.
* It is best used on one long proof that looks as if it repeats itself.
* Of the 14 groups that it still misses, three are short `let`s, which it leaves out on purpose. In at least three more the argument is the same but the calls are different: `rTensor` and `lTensor`,
  `sin` and `cos`, `disjoint_left` and `disjoint_right`. One is in the proof that runs out of time. Nobody has looked into why it misses the others.
* It does not see steps that are not named, such as two bullets with the same tactics.
* It suggests lemmas. [`factor.py`](factor.md) writes them into the file and shortens the proof, but not for constructions (`let`s).

## 6. The proof it began with, and what the other tools say about it

| Part | What it is |
|---|---|
| `k`, `k'`, `r`, `r'` | One construction, used four times: restrict a homomorphism `a` to a subgroup `S`, and take a subgroup that contains the image as the codomain. For submonoids Mathlib has it as `MonoidHom.restrict`. |
| `h_ab`, `h_ab'` | One fact, used twice. Each is one call. |
| `h_a`, `h_a'`, `h_b`, `h_b'` | One fact, used four times. Each is one call. |
| `h_k`, `h_q`, `h_ker`, `h_ne_zero` and their primed forms | Four more facts, each used twice. Here a lemma saves something. |
| `h_range`, `h_r` and their primed forms | Two more, each used twice. Each is one short call. |

The six `have`s are two facts, and a lemma for them alone saves nothing. They are only there for `h_k` and `h_k'` and what follows, so a lemma for `h_k` makes `h_a` and `h_a'` unnecessary.

The whole second half is the first with `L` and `L'`, `M` and `M'`, `a` and `a'`, `b` and `b'`, `f` and `f'` swapped. It cannot be a `have` for all groups inside the proof, because the groups are in different
universes. It has to be a lemma of its own.

| Tool | What it finds in this proof | What it misses |
|---|---|---|
| generalizer (`gen`) | nothing about repeats in 44 attempts | all of it |
| antiunifier (`au`) | 0 in 36 pairs of steps | all of it |
| harder antiunifier (`join`), given a pair of steps | a common form for `h_q`, `h_ker`, `h_range`, `h_ab` with their primed forms, and for `h_a`, `h_a'`, `h_b`, `h_b'` | `h_k`, `h_r`, `h_ne_zero` and their primed forms, the four `let`s, the swap |
| renaming search (`same`) | nothing in this proof | the pairs. The order of the variables counts there, by its definition. It also had a bug with universes, which is fixed now. |
| bundle search | the two commuting squares as hypotheses of 5 theorems | it reads statements, not proofs |
| `common` | nothing | it compares definitions, and these are `let`s |
| `patterns` | shapes such as `fun … ↦ Subtype.ext _` | it counts a theorem once |

`CaseStudies/WithinProof/Swap.lean` has the proof with one definition and five lemmas. The proof of the theorem goes from 57 lines to 29. With the definition and the lemmas it is 75 lines, so
the text as a whole gets longer. It is worth it only if the lemmas are used elsewhere, or for the reader.

## 7. The bar

Written on 2026-12-30, before the tool ran on any of the files below. It was developed on paclib and on the 66 modules of Mathlib in `scripts/gen/repeats_development.txt`.

**The files.** 120 modules of Mathlib with at least 20 lines that begin with `have` or `let`, drawn with a fixed seed (`scripts/gen/repeats.py files 120`). One run, at most 20 seconds for
each proof and 60 for each module.

| | Measure | Bar |
|---|---|---|
| 1 | Proofs that the tool does not finish, of those that it reads | at most 1% |
| 2 | Lemmas that prove at least two steps and take more than one call | at least 8, from at least 6 files |
| 3 | Of 30 of them at random, or of all if there are fewer, those that are real | at least three quarters |
| 4 | Of 20 constructions at random, or of all if there are fewer, those that are real | at least half |
| 5 | Of the repeats that Claude sees in 12 proofs, those that the tool reports | at least half |

**How they are read.**

* A lemma is *real* if the source has the steps written out at least twice, and the proof gets shorter when the lemma stands before it and each step calls it.
* A construction is *real* if the source writes it out at least twice and one definition, a new one or one of Mathlib, says it more briefly.
* For measure 5, 12 theorems with at least 8 `have`s and `let`s are drawn from the same files (`repeats.py proofs 12`). Claude reads the source of each and writes down the groups of
  `have`s and `let`s that have the same argument, before the tool runs. A group counts as found if the tool reports at least two of its members together in any of its lists.
* Claude marks them. A mark that could go either way counts as a failure.

## 8. The first result

One run with the first version. **It fails**, on three of the five measures.

| | Measure | Result | |
|---|---|---|---|
| 1 | Proofs not finished | 1 of 5,698 | pass |
| 2 | Lemmas | 33, from 23 files | pass |
| 3 | Real, of 30 | 6 | fail (bar 23) |
| 4 | Real constructions | 0 of 7 | fail |
| 5 | Repeats seen by Claude that it reports | 2 of 9 | fail (bar 5) |

All 30 facts are in the source twice. In 24 of them a lemma would save little or nothing, mostly because each time is one short call. All 7 constructions are one call of a definition.
The marks are in [repeats-marks.md](repeats-marks.md).

**What changed.** A lemma now has to save words of the source. A construction needs three definitions. Hypotheses can be filled from proofs inside a step.

## 9. The second bar

Written on 2026-12-30, before the second version ran on any of these files: 120 more modules, drawn in the same way (`repeats.py files 120 2`). One run with the same limits.

| | Measure | Bar |
|---|---|---|
| 1 | Proofs that the tool does not finish, of those that it reads | at most 1% |
| 2 | Lemmas | at least 8, from at least 6 files |
| 3 | Of 30 of them at random, or of all if there are fewer, those that are worth it | at least three quarters |
| 4 | Of the repeats that Claude sees in 12 proofs, those that the tool reports | at least 40% |

* A lemma is *worth it* if the source writes the steps out at least twice, and the text of these proofs gets clearly shorter: the calls have at least 8 names, numbers and keywords less in total. The statement of the lemma is
  not counted. If Mathlib has the lemma already, it counts as well, because then the tool points to a step that can be one call.
* Measure 4 is as before, with 12 new proofs (`repeats.py proofs 12 2`).
* Constructions have no bar this time. The first run showed that `let`s with a common form are rare, and that nearly all of them are one call of a definition. All that the tool finds are listed.

## 10. The second result

One run with the second version. **It fails**, on three of the four measures.

| | Measure | Result | |
|---|---|---|---|
| 1 | Proofs not finished | 0 of 6,130 | pass |
| 2 | Lemmas | 6, from 5 files | fail (bar 8 from 6) |
| 3 | Worth it, of all 6 | 4 | fail (bar 5) |
| 4 | Repeats seen by Claude that it reports | 2 of 20 | fail (bar 8) |

**What this showed.** There were two bugs. `paclib repeats` compared statements less thoroughly than `#repeats` did, so it reported nothing for a proof in which `#repeats` found three groups. And a lemma was
given up if only its proof, and not its statement, spoke of a variable. The command line version also left out `private` theorems. With this fixed, the same 120 files give:

| | Measure | Same files, after the fixes |
|---|---|---|
| 1 | Proofs not finished | 1 of 6,328 |
| 2 | Lemmas | 10, from 7 files |
| 3 | Worth it, of all 10 | 8 |
| 4 | Repeats seen by Claude that it reports | 6 of 20 |

This is not a pass. The fixes were made after looking at these files, and measure 4 is under its bar anyway.
