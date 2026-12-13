# Learned abstractions do not compress human Lean proofs: a negative result

*Summary of paclib milestones M1b, M1c, M4a, M1d and C1 (December 2026). Details are in
[M1b.md](M1b.md), [M1c.md](M1c.md), [M4a.md](M4a.md), [M1d.md](M1d.md) and [C1.md](C1.md).
Independent reviews of M1c, M4a, M1d and C1 are in [reviews/](reviews/).*

## Question

paclib set out to apply DreamCoder-style library learning to Lean 4 proofs (SPEC §4–§5). The idea
was to find structure that recurs across proofs, state it once as a library entry (a lemma, a
tactic macro or a general theorem), rewrite the proofs to use it, and measure the gain as source
compression (SPEC §5.1). The learned library would then become the grammar of a proof search
(milestone M2).

Four experiments tested whether such structure exists in sufficient amounts. Each one has a
compile or kernel check on every output, and the last two have a pass/fail bar committed before
the run. Across them they cover about 13,000 written theorems in five corpora.

## Results

Every saving is net: characters of proof text after `:=` (comments removed, whitespace runs
collapsed), plus the full size of the learned library, after every rewritten proof compiles. "Cross-file"
is the part of the net saving that comes from abstractions used in two or more files, in
percentage points of the corpus.

| experiment | what is abstracted | corpus | theorems | net saving | optimistic bound | cross-file |
|---|---|---|---:|---:|---:|---:|
| M1b | proof-term fragments (Stitch), as lemmas | Mathlib slice (3 files, incl. generated decls) | 735 | −0.77% | — | 0.33 |
| M1c | tactic sequences, `simp` sets, `rw` chains, as macros | Mathlib slice (123 files on order and ordered algebra) | 3,832 | −0.41% | −1.22% | 0.09 |
| M4a | statement families, as general theorems | same as M1c | 3,832 | 0.00% | — | 0.00 |
| M1d | M1c + M4a census | *Analysis I* (Tao), `teorth/analysis` | 1,030 | −1.42% | −4.56% | 0.46 |
| M1d | M1c + M4a census | Mathlib `Archive/` + `Counterexamples/` | 1,348 | −0.15% | −0.53% | 0.00 |
| M1d | M1c + M4a census and Stage B | compfiles (competition problems) | 6,526 | −0.98% | −3.66% | 0.71 |
| M1d | M1c | Euclid–Euler, one hand-written file (not counted) | 8 | −0.64% | −2.66% | 0.00 |

* **Optimistic bound.** This is selection only, with no compile check, 3-character macro names,
  constants abstracted as parameters, and windows of up to 10 tactics. It is an upper bound, not
  a result. M1b and M4a have no comparable bound. If M4a's keep rule is ignored, its 26
  compilable general theorems *grow* the corpus by 2.87%.
* **M4a census.** Statement families are common: 62.6% of Mathlib slice theorems are in one, and
  23–34% of the M1d corpora's. General theorems that prove a whole family almost never exist. M4a
  proved 30 of 865 and kept 0. On compfiles, Stage B proved 5 of 563 and kept 0.

## The bars and their verdicts

* **M1b and M1c** had no pass/fail bar. M1c ended with an explicit **no-go for M2 as specified**:
  4 macros kept, 3 of them in a single file.
* **M4a** (bar fixed in commit `1e46457`) was a **FAIL**. The net saving was under 1% and fewer
  than 5 general theorems were kept.
* **M1d** (bar fixed in commit `4bd3a03`) was **INCONCLUSIVE**. To pass, some corpus with at
  least 500 theorems needed a net saving of at least 3%, at least 5 macros used in two or more
  files, and at least 5 of its top 10 macros judged mathematics or a proof technique.
  * No corpus reached 3%, and none had more than 3 of 10.
  * The bar's "method is the limit" branch needed every corpus under 1%. It missed only because
    *Analysis I* reached 1.42%, mostly through local copy-paste in two files. Without those files
    *Analysis I* saves 0.59%.

## What recurs

Two kinds of structure recur, and neither is what the method was meant to find.

1. **Plumbing.** This is what recurs across files, and it appears only in compfiles, the one
   corpus written by many people. Examples:
   * `simp only [Finset.mem_insert, Finset.mem_singleton]`;
   * `apply Finset.sum_congr rfl; intro x _`;
   * `rw [h] at h'; exact h'`;
   * `by_contra h; push Not at h`, which Mathlib already provides as `by_contra!`.

   These are idioms that `simp`, `grind` and existing tactics already absorb. Of each corpus's
   top 10 abstractions, at most 3 are mathematics or a proof technique.
2. **Local sibling lemmas.** These are the same argument repeated a few times inside one file.
   Examples are the interval-endpoint `simp` in *Analysis I*'s boxes-and-cubes file, four degree
   lemmas about one graph in an Erdős-problem file, and Mathlib's `Icc`/`Ico`/`Ioc`/`Ioo`
   families. A person would replace them with one lemma. A text-level learner replaces them with a
   macro that saves characters but not thought.

The corpus matters, but only by a factor of about 3. Less curated proofs are 2–6 times longer
(median 84–219 characters, against 38 in the Mathlib slice) and save 0.4–3.5 times as much as
Mathlib, never ten times as much.

## The Euclid–Euler contrast

On one hand-written proof of the Euclid–Euler theorem (8 theorems, 5,193 characters), the pipeline
did find the repeated block. That block is `sigma_one_apply_prime_pow` followed by `Nat.geomSum_eq`,
copied between the `Euclid` and `Euler` halves. Abstracting it as a macro saves **0.64%** (33
characters in the [case study](case-studies/euclid-euler/README.md)'s accounting, which reports
−0.43%).

A clean-up by hand, guided by the same finding, saved **42%** (5,193 → 3,009 characters, all
statements unchanged and checked). The difference is the level of abstraction. The two blocks
compute one *fact*, `σ (2 ^ k * x) = (2 ^ (k + 1) - 1) * σ x` for odd `x`, and the clean-up
states it as a lemma. Its proof bottoms out in `σ (2 ^ k) = 2 ^ (k + 1) - 1`, which is the helper
lemma Mathlib's Archive proof also states. A learner that rewards repeated *text* cannot see this,
because the parts that repeat mathematically are not the same text.

## Two measurement artifacts, and their size

An independent review of M1d (December 2026) looked for anything that made the method look worse
than it is, and found two artifacts.

1. **The macro library cannot use common tactics or notation.** It imports only Mathlib's basic
   tactic modules, so macros containing `linarith`, `norm_num`, `ring`, `positivity` or
   `field_simp`, or `ℝ`/`∑'`/`⌊⌋₊` notation, fail at the library-compile step and are dropped.
   Importing all of Mathlib is not a fix, because it breaks files whose notation clashes with
   Mathlib's.
   * In *Analysis I*, selection picks 43 macros, which the library compile cuts to 31.
   * The selection before the compile is an upper bound on what fixing this could recover:
     **−1.99%** instead of −1.42% for *Analysis I*, and **−1.13%** instead of −0.98% for
     compfiles.
   * Both figures were re-checked for this summary with `compress.py --dry` at default settings.
2. **Each macro pays for Lean boilerplate.** A `simp`-set macro costs about 300 characters, about
   230 of which are the `syntax … macro_rules …` wrapper. DreamCoder charges a library entry only
   for its body.
   * Rerun with name-plus-body cost (the review's figures, without a compile check), *Analysis I*
     reaches **−3.41%** and compfiles **−2.01%**.
   * Even then, the part used across files is 1.0 and 1.25 points.
   * The extra entries are the same plumbing. *Analysis I*'s top 10 gains two geometric-series
     facts, both in one file, for at most 4 of 10.

Neither artifact changes a verdict. Even with a free library, the rewrites that actually compiled
save at most 2.90% (*Analysis I*), 2.00% (compfiles) and 0.82% (Archive). Neither artifact touched
the cross-file share, which stays near 1%.

## Conclusion

**Learned abstractions as a compression objective are done.** Across five experiments, three
abstraction levels (proof terms, tactic text, statements), five corpora and about 13,000
theorems, learned abstractions never save more than 1.5% net. The structure that recurs across
files is plumbing that existing automation already covers. The repeated mathematics sits in local
sibling lemmas that a text-level learner cannot state.

**SPEC milestone M2 (search with a learned library as its grammar) is dropped.** It presupposed a
library of reusable entries, and no corpus produced one. M3 (dreaming), which builds on M2, falls
with it.

What the evidence does leave open is the Euclid–Euler kind of gain: noticing that two pieces of a
proof establish the same fact, and stating that fact as a lemma.

## C1: can stating a repeated fact as a lemma be done systematically?

Milestone C1 ([C1.md](C1.md), bar fixed in commit `e08e0dc`) tested the Euclid–Euler move. A
script flagged groups of repeated proof structure (M4a families and M1c sequences); Claude Code,
under a fixed protocol, suggested one lemma per group and re-proved the members from it; Lean
checked every result, with every original statement unchanged.

| | *Analysis I* | Archive + Counterexamples | compfiles | all 24 files |
|---|--:|--:|--:|--:|
| flagged groups | 104 | 78 | 190 | 372 |
| with a compiling lemma | 51 (49%) | 4 (5%) | 23 (12%) | 78 (21.0%) |
| files shrinking ≥ 10% | 2 | 0 | 2 | 4 |

* **Verdict: FAIL.** Under a quarter of the groups got a compiling lemma, and only 4 of 24 files
  shrank by 10% or more (PASS needed 8). One of the 4 (`Imo1990P5`) is a plumbing wrapper.
* **Where it works:** files where the author wrote the same *argument* several times. Examples
  are a sum re-indexing written four times (*Analysis I*, 20.7%), a 2,400-character pigeonhole
  argument written twice (`erdos_613`, 20.6%) and a fibre count written six times (`Usa2020P2`,
  14.7%).
* **Lemma quality is the positive result.** 30 of the 53 kept lemmas (57%) are mathematics or a
  proof technique, against at most 3 of 10 for learned macros. Stating a lemma produces real
  statements; learning text does not.
* **Caveats from the review** ([reviews/C1-review.md](reviews/C1-review.md)):
  * "Not PASS" is robust, but the FAIL is close to the line. About a third of the flagged groups
    had members that were already one-liners or corollaries of each other (flagger noise).
    Without them the share is 31%, INCONCLUSIVE.
  * The protocol forbade restructuring a proof around its new lemma. On Euclid–Euler, C1
    recovered the key lemma `σ (2 ^ k) = 2 ^ (k + 1) - 1` but shrank the file by only 2.9%,
    against 42% by hand. C1's shrinks are a lower bound for "state a lemma, then rewrite around
    it".
* **As a linter**, the flagger is right about 2 times in 5 at best (C1 §9): usable as an opt-in
  report, not as a default warning.

## Status (2026-12-13)

* **Closed:** learned abstractions as a compression objective (M1), search with a learned
  library (M2, and M3 with it), and the lemma-suggester line (C1). The tool is not built.
* **Open:** paclib continues. The project owner's next direction is to automate the `have`/`show`
  style of factoring that the Euclid–Euler clean-up used: put proofs in a flat `have …; show …`
  form, decide which steps become `have`s, and recognise when two `have`s are instances of one
  more general statement, which then becomes a lemma. That direction will get its own milestone
  and pre-registered bar in SPEC §8. The lessons above carry over: what pays is a repeated
  *fact*, and what is measured must include the rewrite that the new lemma enables.
