# One lemma for statements that differ in a constant or a type

2026-12-30. The antiunifier (SPEC §7) finds statements that are the same up to the names of variables. Statements that differ in a constant, an
operation, a relation, a numeral or a type were only listed, as [near-misses](antiunifier-near-misses.md). `paclib join` looks for one lemma that
covers such a group.

## 3. The bar

Written on 2026-12-30, before the tool ran on any of the files below. It was developed on paclib, on six files of Mathlib and on files of the C1
sample (`scripts/c1/files.txt`).

**The files.**

* 40 modules of Mathlib with at least 25 theorems, drawn with a fixed seed (`scripts/gen/join_sample.py files`).
* The 28 held-out files of A1 (`scripts/au/heldout/files.txt`), in their copies in H-form. Earlier versions of the antiunifier ran on them, this
  tool did not. They have 23 lemmas that were written by hand for groups of statements (the "gold merges"). A1's successors A2 and A3 each found
  1 of the 23.

One run, with the settings that `scripts/gen/join.py` has, and 90 seconds of joining for each file.

**The measures.**

| | Measure | Bar |
|---|---|---|
| 1 | Of the common lemmas and cases that the tool builds, the share that the kernel rejects | at most 1% |
| 2 | General lemmas kept (`joined`) | at least 20, from at least 10 files |
| 3 | Of 30 of them drawn at random, those worth stating | at least 15 |
| 4 | Of 20 pairs drawn at random where one statement covers the other (`case`), those where the covered one can go or become one call | at least 15 |
| 5 | Gold merges found | at least 5 of 23 |

**How they are read.**

* A general lemma is *worth stating* if its hypotheses are facts that one would assume about the new variables, if they do not say the
  conclusion again, and if it is not one call of a lemma of Mathlib. If there are fewer than 30, all are read, and half of them have to pass.
* A gold merge is *found* if a lemma that the tool keeps (`joined` or `case`) covers steps or theorems of at least two of its places and says what
  the gold lemma says, or more.
* Claude marks them, and the marks are published with the statements. A mark that could go either way counts as a failure.
