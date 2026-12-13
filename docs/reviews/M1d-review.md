# Review of M1d (the corpus study), and whether to pivot or stop

*Independent check of PR #10 (merged into `main` at 92dbfc8), `docs/M1d.md`, `scripts/m1d/`, the committed rewrites (`scripts/m1d/*/edits.json`), the learned libraries (`Paclib/Learned/M1d/`) and the bar in `SPEC.md` §8. I re-extracted *Analysis I* and compfiles from scratch at the pinned commits in a cloud container and reran the selection step under several settings. No code in the repository was changed.*

## 1. Bottom line

* **The numbers are sound.** Every saving in the write-up can be recomputed from the committed rewrites and libraries, to the character. A fresh extraction of *Analysis I* and compfiles gives exactly the same corpus sizes, exclusions and optimistic bounds. The bar was committed before the run and applied unchanged. CI is green on the PR.
* **Verdict by the bar fixed in advance: INCONCLUSIVE, and in practice "the method is the limit".**
  * No corpus reaches 3%. The best is *Analysis I* at 1.42%, then compfiles at 0.98% and Archive at 0.15%.
  * The "method" branch needs *every* corpus under 1%. *Analysis I* misses it at 1.42%. Most of that 1.42% comes from two files, one of which holds 28% of the corpus's proof text.
  * In every corpus, at most 3 of the top 10 abstractions are real mathematics or a real technique (the bar needs 5). What recurs across files is plumbing: `Finset` membership `simp` sets, `by_contra h; push Not at h`, `apply Finset.sum_congr rfl; intro x _`.
* **I found two measurement artifacts that do understate the savings.** Neither changes the verdict.
  * The macro library can't use `linarith`, `norm_num`, `ring`, `positivity` or the `ℝ` notation, so good candidates are thrown out.
  * Every `simp`-set macro pays about 230 characters of Lean boilerplate.
  * Correcting for both, as generously as possible and without the compile check, *Analysis I* reaches about 3.4% and compfiles about 2.0%. The extra savings are the same kind of plumbing, and the part used across files stays at about 1%.
* **Recommendation: stop the library-learning line.** Across five experiments and about 13,000 theorems, learned abstractions never save more than 1.5%. A hand clean-up of your own Euclid–Euler proof saved 42%. The gap comes from work this method can't do. If you want to keep going, the one direction with evidence behind it is a small, time-boxed test of a "find the copy-paste, suggest a lemma" clean-up tool (section 7).

## 2. Plain breakdown per corpus

"Net saving" is what the bar measures: proof text saved, minus the cost of the macro library, after every rewritten proof compiles. The last three columns are increasingly generous estimates of how much it *could* have been (section 4).

| Corpus | Proved theorems | Median proof (chars) | **Net saving** | Macros kept (used in ≥ 2 files) | Real maths/technique in top 10 | If the library were free | Both artifacts fixed (no compile check) | Optimistic bound |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Mathlib slice (M1c baseline) | 3,832 | 38 | **0.41%** | 4 (1) | 3 of 4, all in one file | 0.70% | not rerun | 1.22% |
| *Analysis I* (Tao) | 1,030 | 84 | **1.42%** | 31 (9) | 3 | 2.90% | 3.41% | 4.56% |
| Archive + Counterexamples | 1,348 | 110 | **0.15%** | 13 (1) | 1 | 0.82% | not rerun | 0.53% |
| compfiles | 6,526 | 219 | **0.98%** | 304 (166) | 3 | 2.00% | 2.01% | 3.66% |
| Euclid–Euler (yours, 8 theorems, not counted) | 8 | 272 | 0.64% | 1 (0) | n/a | (2 rewrites) | n/a | 2.66% |

In plain words:

* **Analysis I.** 62% of its theorems are exercises left as `sorry` and are excluded. What's left is mostly *not* the book. 72% of the proof text is the measure-theory companion, and one file (`MeasureTheory.Section_1_2_1`, boxes and dyadic cubes) holds 92,564 of the 336,377 characters. The book chapters alone look like Mathlib (median proof 41 characters) and save 2.0% before paying for the library. The saving is local copy-paste: the same interval-endpoint `simp`, the same degree count repeated in four sibling lemmas of one Erdős-problem file. Without those two files the saving is 0.59%.
* **Archive + Counterexamples.** It behaves like Mathlib, because it *is* reviewed as part of Mathlib. Its 13 macros are copy-paste inside four files (IMO 2024 Q5 and Q3, Grothendieck power, Kuratowski).
* **compfiles.** This is the only real "many authors" corpus, with 6,526 long competition proofs. It's the one place where reuse *across files* appears: 166 macros used in 2 or more files, worth 0.71 of its 0.98 points. That reuse is idiom, though, not mathematics. The top 3 macros are two `Finset` membership `simp` sets and `by_contra h; push Not at h`, which Mathlib already provides as `by_contra!`. Statement-level generalization (M4a Stage B) proved 5 general theorems and kept none, as on Mathlib.
* **Euclid–Euler.** Too small to say anything. One macro, 0.64%, no statement families.

## 3. Are the numbers sound?

| Check | What I did | Result |
|---|---|---|
| Bar fixed before the run | Compared commit order and the `SPEC.md` diff | `4bd3a03` (11:06) adds the bar, before the infrastructure commit (12:04) and the run (14:42). `SPEC.md` is unchanged since, and the write-up applies the bar as written. |
| Savings, library cost, net | Recomputed from `edits.json` and the learned `.lean` files with M1c's size function | Exact match for all four corpora. *Analysis I*: 9,750 − 4,981 = 4,769 (1.418%). Archive: 2,967 − 2,408 = 559. compfiles: 83,184 − 42,586 = 40,598 (0.976%). Euclid–Euler: 220 − 187 = 33. |
| Per-macro statistics | Checked each macro's uses, proofs, files and saving against the rewrites | All 349 macros match. Macros used in 2 or more files: 9, 1, 166, as reported. |
| Rewrite counts | Counted the edits files | 274 / 16 files, 41 / 7, 4,419 / 352, 2 / 1, as reported. |
| Corpus sizes and exclusions | Rebuilt all 106 *Analysis I* modules, then re-extracted *Analysis I* and all 527 compfiles files at the pinned commits | Identical. *Analysis I*: 2,746 written, 1,716 excluded (1,195 with their own `sorry`), 1,030 proved, 336,377 characters, median 84. compfiles: 6,534 / 8 / 6,526, 4,161,245 characters, median 219. |
| Optimistic bounds | Reran the bound settings on the fresh extractions | Identical: −4.56% (*Analysis I*), −3.66% (compfiles). |
| "Without two files: 0.60%" | Removed both files' text and rewrites, and kept only macros that still pay for themselves | 1,334 / 224,399 = **0.59%**. Matches up to rounding. |
| `sorry` exclusion, `problem` command, corpus options | Read `filter.py` and the extractor changes | As described. Excluding theorems that depend on a sorried lemma follows the prompt. Without the `problem` fix, compfiles would have lost its main theorems. |
| Compile / kernel check | CI on the PR head | `build`, `learned-slice` and `m1d-corpora` all green. `m1d-corpora` re-fetches the corpora and recompiles every rewrite. When I checked, the run on `main` was still in progress. |

One wording point. The write-up says the optimistic bounds "stay at" −4.56% and −3.66%. Both are actually *above* the 3% line. That doesn't change anything, because the bound skips the compile check and pretends names are 3 characters long, but it's the honest framing.

## 4. Measurement artifacts that could understate the savings

I looked specifically for anything that would make the method look worse than it is.

**Artifact 1: the macro library can't see common tactics or notation.** The learned library imports only a handful of Mathlib tactic modules (`LIB_IMPORTS` in `scripts/m1c/compress.py`). Before the compile check, *Analysis I* selects 43 macros. When I compiled those 43 against the library's imports, 21 failed. Most failures were `unknown tactic` for `linarith`, `norm_num`, `ring`, `positivity` and `field_simp`, and the rest were `ℝ` / `∑'` / `⌊⌋₊` notation or slot-kind problems. After retries, 31 macros survive. The write-up mentions the notation issue for compfiles' 22 failed *uses*, but not that it removes whole *macros* from *Analysis I*.
* **Size of the effect.** The selection before the compile check is an upper bound on what fixing this could recover: −1.99% instead of −1.42% for *Analysis I*, and −1.13% instead of −0.98% for compfiles.
* **Simply importing all of Mathlib is not a fix.** I tried it. It breaks `Analysis.Misc.Probability`, because Mathlib's `ℙ` notation clashes with the file's own.
* **It affected the Mathlib baseline in the same way**, so the comparisons between corpora stay fair.

**Artifact 2: each macro pays for Lean boilerplate, not just its content.** A `simp`-set macro costs about 300 characters, and about 230 of those are the `syntax … macro_rules …` wrapper. In DreamCoder's own accounting, a library entry costs the size of its body.
* **Size of the effect.** I reran selection with the library charged only for name + body: *Analysis I* reaches **−3.41%**, and compfiles **−2.01%**.
* **The bar didn't ask for this.** It says "M1c net saving", which charges real Lean text. So this is a sensitivity check, not a correction.
* Even at that cost, the macros used in 2 or more files give only 1.0 point (*Analysis I*) and 1.25 points (compfiles).
* The new top 10 for *Analysis I* adds two geometric-series facts about `(1/3)^n`, both inside one measure-theory file. That's 4 of 10 at most, still short of 5.

**A hard ceiling.** Even if the library cost nothing at all, the rewrites that actually compiled save 2.90% (*Analysis I*), 2.00% (compfiles) and 0.82% (Archive). Without changing what M1c is allowed to abstract, no accounting choice gets a compiled run to 3% with real mathematics.

**Checked, no issue:**
* the greedy selection and the overlap rule;
* the reverts after failed compiles (22 proofs in compfiles, 0 elsewhere);
* the Stage B gate (median member proof ≥ 100 characters; only compfiles qualifies at 103).

## 5. Against the bar

| Criterion | Needed | *Analysis I* | Archive | compfiles |
|---|---|---|---|---|
| ≥ 500 proved theorems | yes | 1,030 ✓ | 1,348 ✓ | 6,526 ✓ |
| (1) net saving | ≥ 3% | 1.42% ✗ (3.41% only under the generous accounting) | 0.15% ✗ | 0.98% ✗ |
| (2) kept macros used in ≥ 2 files | ≥ 5 | 9 ✓ | 1 ✗ | 166 ✓ |
| (3) real maths/technique in top 10 | ≥ 5 | 3 ✗ (4 at most) | 1 ✗ | 3 ✗ |
| Under 1% (fail branch) | all corpora | **no, 1.42%** | yes | yes |

**Verdict: INCONCLUSIVE**, as the write-up says. In the terms you set (a corpus at 3% or more, with patterns recurring across files, would mean Mathlib was the problem):
* **No corpus comes close once you ask for the cross-file part.** The cross-file share is 0.46% for *Analysis I* and 0.71% for compfiles.
* **The only thing that keeps this from a clean "method" verdict is local copy-paste** in two *Analysis I* files.

I'd read it as **"method"**. I'd also rate my own judgment calls on criterion (3) as robust: a second reader generous enough to call `apply Finset.sum_congr rfl` a technique still lands at 4 of 10.

## 6. What the five experiments say together

| Experiment | What it searched | Best saving |
|---|---|---:|
| M1b | repeated pieces of compiled proof terms (Mathlib) | 0.77% |
| M1c | repeated tactic text (Mathlib) | 0.41% |
| M4a | general theorems covering families of statements (Mathlib) | 0.00% |
| M1d | M1c + M4a on three less curated corpora | 1.42% |
| Euclid–Euler by hand | a person restructuring one proof | **42%** |

* **Changing the corpus moves the result by a factor of about 3, never by 10.** Less curated code has 2–6 times longer proofs. It also has more cross-file idiom, but the idiom is exactly what `simp`, `grind` and `by_contra!` already absorb.
* **The repeated *mathematics* is always the same shape.** It's sibling lemmas in one file, which a human would turn into one lemma.
* **The Euclid–Euler case study shows the real gap.** The 42% came from noticing that two halves of a proof did the same thing, and stating a lemma. A syntactic learner that rewards repeated text can't see that, because the repeated parts are not the same text.

## 7. Recommendation: pivot or stop

**Stop the DreamCoder-style library-learning line.** That covers learning macros or general theorems to compress proofs: no more corpora, and no M2 search on top of a learned library.
* **The pre-registered tests have answered it.** That's a good outcome for a research question, and it's worth a short write-up.
* **The write-up has a real result.** With pre-registered bars, on about 13,000 theorems in five corpora, learned abstractions save under 1.5%. What recurs is plumbing that automation already covers.
* **Where to put it:** a Lean Zulip post or a short workshop note. M1b to M1d already have most of the text.

**Whether to pivot depends on what you want from paclib:**

1. **If the draw was DreamCoder itself, stop after the write-up.** That theory doesn't transfer to human Lean proofs, and the evidence is now solid.
2. **If the draw was "clean Lean code", run one small, time-boxed test of a clean-up assistant** before investing more.
   * **What it is:** a tool that finds near-duplicate proofs and sibling lemmas, then proposes *one stated lemma* to replace them, the way the Euclid–Euler clean-up did. It's not a compressor.
   * **What it reuses:** M4a's census already finds the sibling families, and M1c's matcher already finds the copy-paste. What's new is proposing a lemma statement and re-proving the siblings from it. Claude can draft it; Lean checks it.
   * **Pass bar (fix it in advance):** on 20–30 files with flagged families (e.g. the *Analysis I* measure-theory files, Archive's IMO files, compfiles), at least a third of the suggestions compile and shrink their file by at least 10%.
   * **If it fails, stop.**
3. **I would *not* make "re-prove with automation" paclib's direction**, even though `docs/M1d.md` §9 suggests it. That space is already well covered:
   * [tryAtEachStep](https://reservoir.lean-lang.org/@dwrensha/tryAtEachStep), by compfiles' own author, runs a tactic at every proof step;
   * [ImProver](https://arxiv.org/abs/2410.04753) (ICLR 2025) and [ImProver 2](https://arxiv.org/pdf/2605.22885);
   * [ProofOptimizer](https://arxiv.org/html/2510.15700v1) (NeurIPS 2025).

   Running tryAtEachStep with `grind` over compfiles would be a cheap afternoon's measurement if you're curious, but paclib would add little there.

**My pick is option 2, preceded by the write-up**, with a hard stop if the lemma-suggestion test fails. If you'd rather not spend more time, option 1 is a perfectly good place to end: the project asked a clear question and got a clear answer.

## 8. Small things to fix if the write-up is revised

* §0 and §9 say the optimistic bounds "stay at" or "are near" 3–5%. Say plainly that both exceed 3%, and why they don't count.
* §4 says the other corpora "compiled cleanly in round 1". That's true for the rewritten proofs, but in *Analysis I* the selection shrank from 43 macros to 31 at the library-compile step, mostly because the library can't parse `linarith`/`ring`/`ℝ`. Report that, with the −1.99% upper bound.
* §8 "0.60%" is 0.59% by my recount. This is negligible.

## 9. Prompt for Claude Code on the laptop (your choice: write up, then test a lemma suggester)

You chose to write up the result and then run one time-boxed test of a lemma suggester. The prompt below does both on one branch, in this order. Paste everything inside the box.

````text
Next paclib step, in two parts: (A) write up the library-learning result, then (B) one time-boxed
test of a "spot the copy-paste, suggest a lemma" clean-up assistant, with a pass/fail bar fixed
before the run. Read SPEC.md, docs/M1c.md, docs/M4a.md, docs/M1d.md,
docs/case-studies/euclid-euler.md and the review paclib/reviews/M1d-review.md (I'll paste it if
you can't see it) first.

Machine and rules (as before).
- Laptop with 8 GB RAM. `lake exe cache get`; never build Mathlib from source. At most 3 Lean jobs.
- New branch; open a PR when done; merge once CI is green.
- Only ask me about real design decisions; otherwise choose what fits SPEC.md and record it.
- Never commit third-party corpus sources (reuse scripts/m1d/fetch.sh and the pinned commits).

PART A: write-up (do this first, commit it on its own).
1. docs/M1-summary.md: a short, self-contained negative result (2–3 pages) covering M1b, M1c,
   M4a and M1d. One table (experiment, corpus, theorems, net saving, optimistic bound, share used
   across files), the pre-registered bars and verdicts, what recurs (plumbing, local sibling
   lemmas), the Euclid–Euler contrast (pipeline −0.64%, hand −42%), and the two measurement
   artifacts from the review (macro library can't use linarith/ring/positivity/ℝ; simp-set
   boilerplate ~230 chars) with their sizes: Analysis I −1.99% before the library compile and
   −3.41% with body-only library cost, compfiles −1.13% / −2.01%. Conclusion: learned
   abstractions as a compression objective are done; SPEC M2 (search with a learned library) is
   dropped.
2. Fix the three small points in docs/M1d.md listed in the review's section 8.
3. SPEC.md: mark M1-line and M2 as closed with a pointer to docs/M1-summary.md.

PART B: lemma-suggester test, milestone "C1".
Before running anything, add the bar below to SPEC.md §8 as milestone C1 and commit it; the
write-up must say it was fixed before the run.

What C1 tests. The Euclid–Euler clean-up saved 42% by noticing that two parts of a proof compute
the same fact and stating that fact as a lemma. C1 tests whether this can be done systematically:
a script FLAGS groups of repeated proof structure; then you (Claude Code), following a fixed
protocol, SUGGEST one lemma per group, state and prove it, and re-prove the group's members from
it; Lean checks everything. Building a fully automatic tool is NOT part of C1; C1 decides whether
it is worth building.

1. Flagger: scripts/c1/flag.py, reusing existing code only.
   - Groups come from (a) the M4a Stage A census families (sibling statements), and (b) M1c
     sequence candidates with 2 or more occurrences in one file, INCLUDING two occurrences in one
     proof (M1c needed 2 proofs; drop that rule here), at least 80 characters of tactic text each.
   - Score each file by the proof characters (M1c metric) in its flagged groups.
2. Sample, fixed by rule before any suggestion is made, committed as scripts/c1/files.txt:
   the 8 highest-scoring files of each of Analysis I, Archive + Counterexamples and compfiles
   (24 files), skipping files whose flagged text is under 500 characters. Plus
   CaseStudies/EuclidEuler/Original.lean as a calibration file, reported separately and not
   counted. Report whether the flagger flags the repeated `Nat.geomSum_eq` block there.
3. Protocol per file (record everything in data/c1/FILE.json and the edited file under
   scripts/c1/edits/; the corpus file itself is never committed, only a patch against the pinned
   commit):
   - Work only on the flagged groups. For each group, propose ONE lemma (statement + proof) that
     the group's members can be proved from, then re-prove the members using it. Each member must
     actually use the new lemma.
   - Every original theorem keeps its name and its exact statement (check as Euclid–Euler did,
     with a Check file that elaborates `example : <old statement> := NewFile.name` for each
     changed theorem), and the file compiles.
   - No other golfing: proofs outside flagged groups are not touched. Do not swap in stronger
     automation (grind, aesop, nlinarith hint lists) except inside the new lemma's own proof.
   - At most 3 attempts per group and 45 minutes per file; a group that fails is reverted and
     recorded as failed, with the reason.
4. Metric (M1c metric, SPEC §5.1): for each file, proof characters of all its theorems before,
   and after including the new lemmas' full declarations (statement AND proof, since a lemma
   costs its statement, unlike an edit to an existing proof). Shrink = (before − after) / before.
   Also: groups flagged, groups with a compiling suggestion, and for each new lemma a one-line
   verdict "mathematics / proof technique / plumbing", as in M1d §7.

Decision bar for C1 (fixed before the run).
- Gate: every changed file compiles with all original statements unchanged, also in CI (add the
  C1 patches to the CI check, as scripts/m1d/check.sh does).
- PASS (worth building the tool) if: at least 8 of the 24 files shrink by 10% or more; at least
  half of all flagged groups get a compiling suggestion; and at least half of the kept lemmas
  are judged mathematics or a proof technique.
- FAIL (stop paclib) if fewer than 4 of the 24 files shrink by 5% or more, or fewer than a
  quarter of the groups get a compiling suggestion.
- INCONCLUSIVE otherwise.

Write-up: docs/C1.md in the style of docs/M1d.md: the bar and the commit that fixed it, the
flagger and the sample, a per-file table (corpus, file, groups, groups suggested, before, after,
shrink), the calibration result on Euclid–Euler, 5 before/after examples with the lemma text,
the lemma verdicts, the time spent per file, limitations (one reader's judgment; the suggester is
Claude by hand, so a built tool could do better or worse), and a clear PASS/FAIL/INCONCLUSIVE
verdict with a recommendation. Add scripts/c1.sh to reproduce the flagging and the checks.
````
