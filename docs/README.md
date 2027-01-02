# The pages in this folder

Start with [ABOUT.md](../ABOUT.md) for what paclib is, [TOOLS.md](../TOOLS.md) for how to run each tool, and [SPEC.md](../SPEC.md) for the goals, the
definition of H-form and the rules. This page says what is in `docs/`.

Each tool has a page, which is its spec: what it should do, how to use it, how it works, how it is tested, and what it can't do yet. These five sections of a page say how
things are now, like ABOUT, TOOLS and the SPEC. What comes after them, and most of the other pages, are dated records: they say what a tool did on a certain day, and
their numbers are from then.

## The tools

| Page | What it is about |
|---|---|
| [h-formalizer.md](h-formalizer.md) | Putting proofs into H-form |
| [skills/h-form](skills/h-form/SKILL.md) | The skill for the proofs that the H-formalizer can't finish |
| [antiunifier.md](antiunifier.md) | Finding statements that are the same up to renaming variables. The runs on paclib and Tau Ceti are in [antiunifier-runs.md](antiunifier-runs.md), and the statements that nearly match in [antiunifier-near-misses.md](antiunifier-near-misses.md) |
| [generalize.md](generalize.md) | Turning constants into variables, and all the other ways to generalize. The results that were read and marked are in [generalize-sample.md](generalize-sample.md), [generalize-sample-2.md](generalize-sample-2.md) and [generalize-definitions.md](generalize-definitions.md) |
| [repeats.md](repeats.md) | Repeated parts inside one proof. The results that were read and marked are in [repeats-marks.md](repeats-marks.md) |
| [join.md](join.md) | One general lemma for statements that differ in a constant or a type |
| [factor.md](factor.md) | Turning the repeats that the antiunifier, join and `#repeats` find into lemmas, in any project. The results that were read and marked are in [factor-marks.md](factor-marks.md) |
| [weaker-classes.md](weaker-classes.md) | Type classes that are stronger than a proof needs |
| [ring-systems.md](ring-systems.md) | Theorems about several rings, stated for a system of any number |
| [bundles.md](bundles.md) | Hypotheses that go together |
| [families.md](families.md) | Bundles about two, three or four objects, read as a family of any size |
| [D1.md](D1.md) | Definitions that share a part |
| [patterns.md](patterns.md) | Shapes that recur in proofs, with the whole list in [patterns-list.md](patterns-list.md) |
| [naming.md](naming.md) | Mathlib-style names for statements |
| [exact-rule.md](exact-rule.md) | Leaving out what Mathlib already proves |
| [review-check.md](review-check.md) | Checking what a pull request adds to the library |
| [graph.md](graph.md) | The graph of paclib in layers |
| [english.md](english.md) | Statements and proofs in English |
| [existing-tools.md](existing-tools.md) | What came of running the tools on all of paclib, three times so far. A record, not a spec |
| [history.md](history.md) | The milestones and rounds so far, and what was settled in each |

## Where the mathematics comes from

[corpora.md](corpora.md) lists the repositories, with sizes, licences and the order. One page for each source says what paclib took, how it was chosen, whom to credit and what is left:

| Page | Source |
|---|---|
| [A5-library.md](A5-library.md) | formal-math and openai/math: the statements that repeat in their VP ≠ VNP and ETH projects |
| [crypto-notes.md](crypto-notes.md) | crypto-notes |
| [cslib-formal-conjectures.md](cslib-formal-conjectures.md) | CSLib and formal-conjectures |
| [tau-ceti-abc-lean.md](tau-ceti-abc-lean.md) | Tau Ceti and abc-lean |
| [stacks.md](stacks.md) | the Stacks project |
| [cfsg.md](cfsg.md) | the classification of finite simple groups |
| [gln.md](gln.md) | gln, on the Langlands correspondence |

## The experiments, in order

These are kept as they were written. Section numbers of the SPEC in pages dated before 2026-12-24 mean [SPEC-v0.7.md](SPEC-v0.7.md).

| Page | Question |
|---|---|
| [M0.md](M0.md), [M1a.md](M1a.md) | Can proofs be read out of Lean, put in a normal form and written back? |
| [M1b.md](M1b.md), [M1c.md](M1c.md), [M1d.md](M1d.md) | Does a learned library make proofs shorter? [M1-summary.md](M1-summary.md) has the answer in one place |
| [M4a.md](M4a.md) | Do families of similar theorems become one general theorem? |
| [C1.md](C1.md) | Can lemmas be suggested for groups of repeated steps? |
| [case-studies/euclid-euler](case-studies/euclid-euler/README.md) | What does the pipeline do to a proof of the Euclid–Euler theorem? |
| [E1.md](E1.md), [e1/](e1/) | Can a tool put proofs into a flat `have` and `show` form? This became the H-formalizer. [E1-hand.lean.txt](E1-hand.lean.txt) and [E1-hand2.diff](E1-hand2.diff) are proofs done by hand on the way |
| [A1.md](A1.md) | The antiunifier's three versions, A1, A2 and A3 |
| [A4.md](A4.md), [A4-lemmas.md](A4-lemmas.md) | Names for shared lemmas, and matching across files |
| [A5.md](A5.md), [A5-lemmas.md](A5-lemmas.md) | The tools on large projects by AI models |
| [reviews/](reviews/README.md) | Independent reviews of the milestones from M1c to C1 |
| [compute.md](compute.md) | The machines, and what the laptop's GPU can do. From the first week; nothing needs a GPU now |
