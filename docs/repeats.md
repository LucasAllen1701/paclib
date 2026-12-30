# Repeated parts inside one proof

2026-12-30. In the proof of `MonoidHom.relIndex_range_ker_mul_of_finite_ker` (`Paclib/GroupTheory/GroupExtension/Basic.lean`) six `have`s and four `let`s look alike.
The project owner asked whether they can be generalized, and whether our generalizer finds that by itself. The other tools compare theorems, or steps of different proofs.
`#repeats` and `paclib repeats` look inside one proof.

## 4. The bar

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

## 6. The second bar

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
