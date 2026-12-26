# The generalization tools

Two kinds of generalization, both as the project owner described them (2026-12-26):

- **Definitions.** Constants become variables. The old definition is the new one at those constants.
- **Lemmas.** Start from the proof. Constants become variables, and the properties of those constants that
  the proof uses become new hypotheses.

## The bar

Written on 2026-12-26, before the run it applies to (SPEC §10.3).

**Sample.** 24 Mathlib files picked at random (`batch.py run --sample 1 24 --limit 5`), at most five
theorems from each. The tool was developed on another random sample (seed 0) and has not been run on
these files. It tries each constant of a theorem's statement on its own.

**What counts.** The kernel checks every general theorem, and the old theorem as a case of it. An attempt is
`general` if that works and the proof is not just one of the new hypotheses.

| | Measure | Bar | On the development files |
|---|---|---|---|
| 1 | Attempts whose result the kernel rejects | at most 1% | 0 of 424 |
| 2 | Theorems with at least one `general` result | at least 60% | 35 of 52 (67%) |
| 3 | Of 30 `general` results picked at random, those worth stating | at least half | not measured |

For 3, a result is **worth stating** if each new hypothesis is a plain property of the replaced constant, or
if there is none. It is not if a hypothesis is most of the theorem again, or is a step of the proof that says
nothing by itself. Claude judges this by reading, and the 30 results are published with their marks.
The tool passes if all three hold.
