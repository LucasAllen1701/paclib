# What has been done so far

The milestones of paclib, their results and what was decided on the way. This was §8 of the SPEC until 2027-01-02. What comes next is in [SPEC §8](../SPEC.md#8-the-plan). [README.md](README.md) lists the page of each experiment.

## 1. Milestones, up to 27 December 2026

Every milestone from M4a to A2 had a pass/fail bar that was written down before the run. The bars are in v0.7 §8. All dates are in December 2026.

| Milestone | Question | Result |
|---|---|---|
| **M0** | Can proofs be read out of Lean and written back? | **Yes.** 100% of the toy corpus, 99.7% of a Mathlib slice ([M0](M0.md)) |
| **M1a** | Can repeated sub-proofs become `have`s? | **Done**, same rates ([M1a](M1a.md)) |
| **M1b, M1c** | Does a learned library shorten Mathlib proofs? | **Barely.** 0.77% and 0.41% ([M1b](M1b.md), [M1c](M1c.md)) |
| **M4a** | Can families of similar theorems become one general theorem? | **FAIL.** 865 families, 30 provable, none worth its size ([M4a](M4a.md)) |
| **M1d** | Does less polished code compress better? | **INCONCLUSIVE.** At most 1.42% ([M1d](M1d.md)) |
| **C1** | Can Claude suggest a lemma for each group of repeated steps? | **FAIL.** 21% of 372 groups. 57% of the lemmas kept were real mathematics or a proof technique ([C1](C1.md)) |
| **E1** | Can proofs be put into a flat `have`/`show` form by a tool? | **FAIL** against its first bar. Continued with a new definition, and **done for now** at 85–88% ([E1](E1.md)) |
| **A1** | Can the antiunifier find the lemmas a careful person would? | **FAIL.** 1 of 22 ([A1](A1.md) §5) |
| **A2** | Can it merge repeated arguments? | **FAIL.** 1 of 23 ([A1](A1.md) §11) |
| **A3** | Can it factor out statements that are the same up to relabeling variables? | **Yes, within one file.** 146 of 220 groups on the test files. It had no bar ([A1](A1.md) §12) |
| **Generalizer** | Can constants in a proof or definition become variables, with what the proof uses as hypotheses? | **First version: FAIL**, 13 of 30 lemmas worth stating. **With the rules of SPEC §9.4: PASS**, 23 of 30 lemmas (bar 15) and 21 of 30 definitions (bar 20), on files not seen before ([generalize](generalize.md)) |
| **A4** | Can it also name its lemmas, match across files, and place each lemma by SPEC §9.1? | **Yes.** On 13 measure theory files: 228 of 268 groups factored, 18 of the 22 that span files. It had no bar ([A4](A4.md)) |
| **A5** | Do the tools work on large projects written by AI models, and do two proofs of one theorem share anything? | **They run**, on four large projects. The two VP ≠ VNP proofs share no statement, and the two refutations of ETH five small ones. 341 statements that repeat inside the projects were candidates for paclib ([A5](A5.md)). It had no bar |

**What we learned.** Across five corpora and about 13,000 theorems, a learned library never saved more than 1.5% ([M1-summary.md](M1-summary.md)). What repeats across files is mostly routine tactic text that `simp` and `grind` already handle. What is worth sharing is a repeated *fact*. In the [Euclid–Euler case study](case-studies/euclid-euler/README.md), copying the repeated text into a macro saved less than 1%, while a clean-up by hand that stated the repeated fact as a lemma shortened the proof by 42%. H-form and the antiunifier come from that observation.

**Dropped.** Wake search (M2) and dreaming (M3) needed a learned library, and there wasn't one. Reorganizing files (M5) was a way to save space, so it is set aside too **(open)**.

The trial of definitions (**D1**, 2026-12-25) asked whether definitions have parts that match exactly, up to renaming. They do: Mathlib has 243 groups of definitions that share a part, and 96 of them have no name or link that the
search could see ([D1](D1.md)). Two shared parts were carried through by hand, and they are paclib's first definitions of its own: `IsRoundedDiv` and `AdaptedIntegrable`.

## 2. Since 27 December: feeding paclib, and work in rounds

Only three tools have had a bar since the generalizer, all in round 4: join, the search for repeats inside one proof, and the step that turns repeats into lemmas. The library grows from other repositories ([SPEC §9.6](../SPEC.md#96-how-mathematics-comes-in)), and the tools are built and tried on it as it grows. Since 28 December the work goes in rounds of four turns, one pull request at a time (project owner, 2026-12-28): build a tool, test the tools, add mathematics, run the existing tools on paclib. Claude decides which tool and which mathematics come next.

| Round | Tool | Test | Mathematics | Running the tools on paclib |
|---|---|---|---|---|
| Before the rounds | review check, H-formalizer for files, patterns census, bundle search, families | antiunifier on paclib and Tau Ceti ([runs](antiunifier-runs.md)) | crypto-notes, CSLib, formal-conjectures, Tau Ceti, abc-lean, and the A5 statements | — |
| 1 | [graph](graph.md) | theorems for systems of rings, by hand ([ring systems](ring-systems.md) §7) | [Stacks](stacks.md) | 16 lemmas more general, five new, six out ([existing tools](existing-tools.md) §1 to §5) |
| 2 | [translator into English](english.md) | naming tool, on the names overruled before ([naming](naming.md)) | [CFSG](cfsg.md) | 86 lemmas more general, most with weaker type classes; seven new, four out (§6 there) |
| 3 | theorems for systems of rings ([ring systems](ring-systems.md)), and a search for weaker classes ([weaker classes](weaker-classes.md)) | translator, on three proofs that the owner rewrote | [gln](gln.md) | 14 lemmas with weaker assumptions; short exact sequences as arguments (§8 there) |
| 4, under way | [join](join.md), for statements that differ in a constant or a type, and [repeats inside one proof](repeats.md). Then the step that [turns repeats into lemmas](factor.md) | | | |

Since 2027-01-01 the order is another one (project owner): the tools are finished first, and mathematics comes after them ([SPEC §8](../SPEC.md#8-the-plan)).

## 3. What was settled on the way

- **Patterns census.** Patterns are a **catalogue**, not tactics (project owner, 2026-12-28, [patterns](patterns.md)). A shape that turns out to state a fact becomes a lemma, as three have so far (Claude's addition).
- **Bundles are real objects**, and paclib wants to keep them (project owner, 2026-12-28, [bundles](bundles.md)). Three structures have been written by hand: two for Tau Ceti (§8 there), and `RingSystem` for the homomorphisms between several rings, after an idea of the project owner ([ring systems](ring-systems.md) §6). Theorems about several rings are stated for a `RingSystem` and not for three explicit rings, and Mathlib's theorems apply to one as they are (§7 there). `GroupExtension`, a structure of Mathlib, came into use the same way.
- **Generalization is part of the work now** (project owner, 2026-12-26). It was parked until the basics were done.
- **The naming tool is good enough for drafts** (agreed with the project owner, 2026-12-30). The same statement always gets the same name, which is its main point, and the names need not be perfect. What is still worth fixing is a name that misleads, such as one that leaves out a hypothesis without which the statement is false. The tool names new lemmas and never renames old ones by itself.
- **H-form stays as it is** (project owner, 2026-12-30, [SPEC §6.3](../SPEC.md#63-details)).
- **Join missed its bar twice** (2026-12-30, [join](join.md)), each time on files not seen before. The first version had 3 of 30 lemmas worth stating (bar 15), and found none of A2's 23 target lemmas (bar 5). The second kept 8 lemmas from 80 files (bar 15), and 4 of them are worth stating (bar half). Two ways to make it see more, a standard form for statements and unfolding definitions, found no new general lemma on the same 80 files (2027-01-02), so neither was kept.
- **The search for repeats inside one proof missed its bar twice** (2026-12-30, [repeats](repeats.md)), each time on files not seen before. In the second run it found 6 lemmas in 120 files (bar 8), 4 of them worth it (bar 5), and 2 of 20 repeats that Claude saw by reading (bar 8). It does find what the project owner noticed in `MonoidHom.relIndex_range_ker_mul_of_finite_ker`.
- **Repeats become lemmas in any project** (2027-01-02, [factor](factor.md)). One step writes the lemma and the calls for what the antiunifier, join and the search inside one proof find. It missed one measure of its bar in each of two runs on files not seen before. In the first, 56% of the repeats became lemmas (bar 70%), and in the second 93%. Of the lemmas, 10 of 20 and then 6 of 20 were worth having (bar 10). No file broke in 138.
- **Join keeps two general lemmas** when neither follows from the other (project owner, 2027-01-02).
