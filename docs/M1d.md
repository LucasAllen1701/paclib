# M1d: is the corpus the limit, or the method?

M1b (proof terms, −0.77%), M1c (tactic scripts, −0.41%) and M4a (statement families, 0.00%) all
found almost no reusable structure in a Mathlib slice. Mathlib is curated hard (SPEC risk R8), so
these results could be measuring Mathlib rather than the method. M1d reruns the **unchanged**
M1c pipeline and the M4a Stage A census on three less curated corpora and compares them with the
Mathlib numbers.

**Answer: INCONCLUSIVE by the bar fixed before the run (§0), and close to "method".**

* No corpus passes. The best M1c net saving is **−1.42%** (*Analysis I*, 1,030 proved theorems),
  then **−0.98%** (compfiles, 6,526) and **−0.15%** (Archive + Counterexamples, 1,348). The bar
  needs 3%.
* The fail branch ("every corpus under 1%") misses by one corpus: *Analysis I* is at 1.42%, and
  most of that comes from two files (§4).
* The corpus does matter, but by a factor, not by an order of magnitude. Relative to the Mathlib
  slice (−0.41%), *Analysis I* saves 3.5 times as much and compfiles 2.4 times as much. The
  optimistic bounds, −4.56% and −3.66%, do exceed 3%. They do not count towards the bar, because
  they skip the compile check and pretend every macro name is 3 characters long. The bar measures
  the compiled M1c net saving.
* Cross-file reuse appears for the first time: in compfiles, 166 of the 304 kept macros are used
  in 2 or more files. What they capture is **plumbing**: `simp only [Finset.mem_insert,
  Finset.mem_singleton]`, `apply Finset.sum_congr rfl; intro x _`, `by_contra h; push Not at h`.
  Of the top 10 in each corpus, at most 3 are mathematics or a proof technique (§7).
* Statement families are rarer than in Mathlib: 23–34% of theorems are in a family (Mathlib
  63%). M4a Stage B ran on compfiles, the only corpus whose family members have long enough
  proofs. It proved 5 general theorems and kept none (0.00%), as on Mathlib (§5).
* Every kept macro and every rewritten proof compiles: 16, 7 and 352 rewritten files, 4,734
  rewrites in all. CI re-checks them.

**Recommendation (§9):** treat "method" as the practical answer. Stop pursuing tactic-text
compression as the route to M2. No further corpus is likely to reach the bar. The optimistic
bounds exceed 3% (−4.56%, −3.66%), but only by skipping the compile check and using 3-character
names, and what they add is plumbing. For the overall picture, see [M1-summary.md](M1-summary.md).

Reproduce with `scripts/m1d.sh` (needs `lake exe cache get`; Mathlib is never built from source).
It fetches the corpora at their pinned commits, builds what they import, and runs everything
below. It takes about 8 hours on the 8 GB laptop with 3 Lean jobs, most of it for compfiles
(M1c about 2.5 hours, M4a Stage B about 3, dominated by importing each host file).

## 0. The bar, fixed before the run

The decision bar was written into SPEC.md §8 as milestone M1d **before anything was run**, in
commit `4bd3a03` ("SPEC §8: fix the M1d (corpus study) decision bar before the run", 2026-12-12
11:06, before the first corpus was fetched or built). This document applies it unchanged:

* **Gate:** every kept abstraction and every rewritten proof compiles, also in CI.
* **CORPUS IS THE LIMIT (pass)** if, on at least one non-Mathlib corpus with 500 or more proved
  theorems: (1) M1c net saving of at least 3%; (2) at least 5 kept abstractions used in 2 or more
  files; (3) at least 5 of the top 10 judged real mathematics or a real proof technique rather
  than plumbing.
* **METHOD IS THE LIMIT (fail)** if every corpus's M1c net saving is under 1%.
* **INCONCLUSIVE** otherwise. A corpus with fewer than 500 proved theorems is reported, but it is
  too small to decide on its own.
* M4a Stage B runs on a corpus only if the median proof length of its family members is at least
  100 characters (M4a showed that a one-line use costs about 30 characters).

| corpus | proved | (1) net ≥ 3% | (2) ≥ 5 kept in ≥ 2 files | (3) ≥ 5 of top 10 real | pass? | net ≥ 1%? |
|---|---:|---|---|---|---|---|
| Analysis I | 1,030 | −1.42%: no | 9: yes | 3: no | no | **yes** |
| Archive + Counterexamples | 1,348 | −0.15%: no | 1: no | 1: no | no | no |
| compfiles | 6,526 | −0.98%: no | 166: yes | 3: no | no | no |
| Euclid–Euler (not counted; 8 theorems) | 8 | −0.64% | 0 | — | — | — |

Gate: met (§4). Pass: no corpus. Fail: no, because *Analysis I* is at 1.42%. **Verdict:
INCONCLUSIVE.**

## 1. Corpora

| corpus | source, pinned | licence | what is in it |
|---|---|---|---|
| **Analysis I** | [teorth/analysis](https://github.com/teorth/analysis) @ `554b68e71ada4b4af7d48e860179a67400fc4ec7` (latest `main`, 2026-11-28) | Apache-2.0 | the `Analysis` library: the import closure of `Analysis.lean`, 106 files |
| **Archive + Counterexamples** | Mathlib `Archive/` and `Counterexamples/` @ `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (paclib's pinned Mathlib, `v4.36.0`) | Apache-2.0 | all 87 + 31 files |
| **compfiles** | [dwrensha/compfiles](https://github.com/dwrensha/compfiles) @ `238fdcc7644e89452b772cebb3ab717bfed7e9f9` (2026-12-05) | Apache-2.0 | all 527 problem files in `Compfiles/` |
| Euclid–Euler (original) | `CaseStudies/EuclidEuler/Original.lean` (this repository) | Apache-2.0 (paclib) | 1 file in Lucas's own style; reported separately, not counted for the bar |
| Mathlib slice (baseline) | the M1c corpus, `scripts/m1c/corpus.txt` | Apache-2.0 | 123 files on order and ordered algebra; numbers from [M1c.md](M1c.md) and [M4a.md](M4a.md), not rerun |

**Pinning and fetching.** `scripts/m1d/fetch.sh` checks out each third-party corpus at its commit
into `.lake/corpora/` (ignored by git). No corpus source is committed. The repository holds only
the module lists (`scripts/m1d/NAME.txt`), each corpus's lakefile options
(`scripts/m1d/NAME.opts`), the rewrites (`scripts/m1d/NAME/edits.json`) and the learned libraries
(`deprecated/Learned/M1d/`). No corpus is part of paclib's default `lake build`; the new `lean_lib`s
(`LearnedCorpora`, `ProblemExtraction`, `Compfiles`) are not default targets.

* **Analysis I.** Its lake-manifest pins Lean v4.36.0 and the same Mathlib commit as paclib, so the
  Mathlib cache is shared. Of its 107 Lean files, 106 are in the import closure of `Analysis.lean`.
  The one left out, `Analysis/Misc/equational.lean`, is not part of the library. **No file had to
  be skipped**: the library imports only Mathlib and itself (no Verso, no doc-gen4), and all 106
  files compile with plain `lean`. Besides the book chapters (`Section_*`, `Appendix_*`), the
  library has a `MeasureTheory` part (a companion to Tao's measure theory text) and `Misc` files
  (Erdős problems, a units system). All are included, and §2 splits the numbers by area, because
  the split matters.
* **compfiles.** The latest commit pins Lean v4.37.0-rc2. The last commit that pins Lean v4.36.0
  and Mathlib `fc4f59e5` is `238fdcc` (2026-12-05). Its manifest matches paclib's for every shared
  package, so that commit is used. compfiles states its problems with its own `problem` command (a
  synonym of `theorem`) and gives answers with `determine` (a definition).
* **Archive + Counterexamples** are one corpus, as in the task. Mathlib builds them with
  `maxSynthPendingDepth = 3` and `autoImplicit = false` (§3).

**Exclusions: `sorry`.** A theorem is excluded if its axioms include `sorryAx`: either its own
proof contains a `sorry`, or it uses, through any chain of declarations, one that does. The
extractor computes this with `collectAxioms` right after elaborating the theorem.

| corpus | written theorems | excluded | `sorry` in own proof | through a dependency | proved |
|---|---:|---:|---:|---:|---:|
| Analysis I | 2,746 | 1,716 | 1,195 | 521 | 1,030 |
| Archive + Counterexamples | 1,348 | 0 | 0 | 0 | 1,348 |
| compfiles | 6,534 | 8 | 8 | 0 | 6,526 |
| Euclid–Euler (original) | 8 | 0 | 0 | 0 | 8 |

In *Analysis I* the exercises are `sorry` by design, so 62% of the written theorems are excluded:
74% in the book chapters and 55% in `MeasureTheory`.

## 2. Corpus statistics

The metric is M1c's (SPEC §5.1): characters of proof text after `:=`, comments removed, whitespace
runs collapsed. Only written `theorem` and `lemma` commands (and compfiles' `problem`) count, and
declarations generated by attributes are never recorded. All numbers are over proved theorems.

| corpus | files | written theorems | excluded (sorry) | proved | proof chars | `by` proofs | chars in `by` | median proof | median `by` proof |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Analysis I | 106 | 2,746 | 1,716 | 1,030 | 336,377 | 83.5% | 98.3% | 84 | 117 |
| Archive + Counterexamples | 118 | 1,348 | 0 | 1,348 | 360,997 | 72.0% | 92.1% | 110 | 176 |
| compfiles | 527 | 6,534 | 8 | 6,526 | 4,161,245 | 89.9% | 98.8% | 219 | 262 |
| Euclid–Euler (original) | 1 | 8 | 0 | 8 | 5,193 | 100.0% | 100.0% | 272 | 272 |
| Mathlib slice (M1c baseline) | 123 | 3,832 | 0 | 3,832 | 225,402 | 35.3% | 53% | 38 | 56 |

**Analysis I** by area:

| area | files | proved | excluded | proof chars | `by` | median | median `by` |
|---|---:|---:|---:|---:|---:|---:|---:|
| Analysis (book chapters: `Section_*`, `Appendix_*`) | 74 | 457 | 1272 | 43,030 | 77.5% | 41 | 51.5 |
| Analysis.MeasureTheory | 18 | 366 | 444 | 242,093 | 92.1% | 279 | 323 |
| Analysis.Misc | 13 | 201 | 0 | 50,750 | 83.1% | 55 | 80 |
| Analysis.Tools | 1 | 6 | 0 | 504 | 33.3% | 38 | 179 |

**Archive + Counterexamples** by area:

| area | files | proved | excluded | proof chars | `by` | median | median `by` |
|---|---:|---:|---:|---:|---:|---:|---:|
| Archive (top-level files) | 8 | 185 | 0 | 27,264 | 65.9% | 64 | 98 |
| Archive.Examples | 7 | 26 | 0 | 3,769 | 73.1% | 95.5 | 100 |
| Archive.Imo | 55 | 527 | 0 | 171,993 | 76.7% | 153 | 224 |
| Archive.MiuLanguage | 3 | 25 | 0 | 6,864 | 96.0% | 193 | 216 |
| Archive.OxfordInvariants | 1 | 1 | 0 | 2,207 | 100.0% | 2207 | 2207 |
| Archive.Wiedijk100Theorems | 13 | 164 | 0 | 55,431 | 75.0% | 132 | 235 |
| Counterexamples | 31 | 420 | 0 | 93,469 | 66.2% | 92 | 151 |

All three corpora have much longer proofs than the Mathlib slice. The median proof is 2 to 6 times
as long, and 72–90% of proofs are `by` blocks (Mathlib: 35%). In *Analysis I* the book chapters
(the area `Analysis` above) are short and Mathlib-like (median 41); most of the proof text is in
`MeasureTheory` (242k of 336k characters, median 279). On its own, the book would have 457 proved
theorems, under the 500 needed to decide.

## 3. Method: what was reused, and what had to change

**Reused unchanged:** the M1c compressor (`scripts/m1c/compress.py`) with its default settings
(sequences of 1–6 tactics with up to 3 identifier parameters, simp sets and rw prefixes of 2–4
lemmas, greedy MDL selection, at least 2 proofs per macro); its compile loop (the library, then
every corpus file rewritten and compiled, failures reverted, repeat); its optimistic-bound settings
(`--dry --name-len 3 --generic --max-arity 6 --max-len 10`); the CI re-check
(`scripts/m1c/check.py`, one edits file per corpus); and the M4a census and Stage B scripts.

**Changes needed to run on these corpora.** None of them changes a Mathlib result.

* **Corpus options.** M1c compiled Mathlib files with plain `lake env lean`, without Mathlib's
  lakefile options. That does not matter for the Mathlib slice, but it does for the Archive: 55
  theorems in `Counterexamples.GrothendieckPower` and `Counterexamples.CliffordAlgebraNotInjective`
  fail to elaborate without `maxSynthPendingDepth = 3`, get `sorry` from the elaborator, and would
  have been excluded. Each corpus's lakefile options are now passed to the extractor
  (`-Dname=value`) and to every compile check (`LEAN_ARGS`). *Analysis I*'s only option is
  `doc.verso` (Verso docstrings). It does not affect proofs and is not passed.
* **Elaboration errors were never counted.** The extractor's error count was always 0, because Lean
  4.36 does not keep each command's messages in the log the frontend returns at the end. It now
  counts the errors of each command. The M1c statement that all 123 Mathlib files elaborate
  without errors still holds: M1c's baseline compile of the 123 files found none.
* **`sorry` flag**, recorded per theorem (§1).
* **compfiles' `problem` command** is recognized as a theorem. Without it, the main result of
  every problem file would be missing, and only its auxiliary lemmas would count.
* **Smaller fixes:**
  * module names that are not identifiers (`Analysis.Misc.«Real-EReal-ENNReal»`) in the import
    graph and the extractor;
  * the learned import is now placed after `module` in a file that has no imports
    (`Archive.Examples.IfNormalization.Statement`);
  * a token recorded twice (inside `{a, b}` set notation) was substituted twice when building a
    macro, which crashed the bound run on the Archive.
* **Building the corpora.** Lake has no job limit, and a Lean job needs about 1 GB, so
  `scripts/m1d/build.py` compiles corpus modules 3 at a time with `lean -o` into paclib's build
  directory (all of *Analysis I*; the 209 compfiles files that Stage B imports). The few Archive
  modules that other Archive files import are built with `lake build MODULE`.

**Choices made without asking (per SPEC):**

* *Analysis I*: the whole `Analysis` library, including `MeasureTheory` and `Misc`, because the
  task says "the `Analysis` library".
* Archive and Counterexamples form one corpus, as listed in the task.
* compfiles' `problem` statements count as written theorems. Its `determine` answers are
  definitions, so they do not count, as for any `def`.
* A theorem whose proof has no `sorry` but that depends on a sorried declaration is excluded, as
  the task says.

## 4. M1c results

| corpus | proved | before | after (incl. library) | net change | kept | kept, ≥ 2 files | bound | bound, ≥ 2 files |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Analysis I | 1,030 | 336,377 | 331,608 | -1.42% | 31 | 9 | -4.56% | -1.52% |
| Archive + Counterexamples | 1,348 | 360,997 | 360,438 | -0.15% | 13 | 1 | -0.53% | -0.01% |
| compfiles | 6,526 | 4,161,245 | 4,120,647 | -0.98% | 304 | 166 | -3.66% | -2.83% |
| Euclid–Euler (original) | 8 | 5,193 | 5,160 | -0.64% | 1 | 0 | -2.66% | +0.00% |
| Mathlib slice (M1c baseline) | 3,832 | 225,402 | 224,482 | -0.41% | 4 | 1 | -1.22% | -0.40% |

"Bound" is the optimistic setting of M1c §7: selection only, no compile check, so it is an upper
bound. "≥ 2 files" counts only abstractions used in at least two files.

**Gate: met.** In every corpus, every kept macro compiles and every rewritten proof compiles in
its file: *Analysis I* 16 files (274 rewrites), Archive 7 (41), compfiles 352 (4,419),
Euclid–Euler 1 (2). In compfiles, 22 rewritten proofs failed in round 1 and were reverted; round 2
compiled cleanly. In the other corpora every rewritten proof compiled in round 1. CI (`m1d-corpora` job,
`scripts/m1d/check.sh`) fetches the corpora at their pinned commits and re-applies and compiles
every rewrite.

**Macros lost at the library-compile step.** Before any proof is rewritten, the learned library
itself is compiled. That library imports only Mathlib's basic tactic modules, so any macro that
uses `linarith`, `norm_num`, `ring`, `positivity` or `field_simp`, or notation such as `ℝ`, `∑'` or
`⌊⌋₊`, fails there. Such macros are banned and the selection is redone.
* **Analysis I:** selection first picks 43 macros, 13 candidates are banned, and 31 are kept.
* **compfiles:** 373 macros are picked first and 304 are kept.
* **Upper bound on the loss:** the selection before this step would save **−1.99%** for *Analysis
  I* (instead of −1.42%) and **−1.13%** for compfiles (instead of −0.98%). It is an upper bound
  because not all of those macros' uses would compile. Both numbers come from `compress.py --dry`
  at default settings.
* **Effect on the comparison:** the Mathlib baseline had the same restriction, so the comparison
  between corpora stays fair.
* **Not a fix:** importing all of Mathlib into the library breaks `Analysis.Misc.Probability`,
  whose `ℙ` notation clashes with Mathlib's (from the independent review of M1d).

**Where the savings come from.**

* *Analysis I* saves 9,750 characters of proof text and pays 4,981 for the library. Two files give
  59% of the saving: `MeasureTheory.Section_1_2_1` (boxes and dyadic cubes, 3,982 characters) and
  `Misc.erdos_613` (four sibling degree lemmas of one graph, 1,731). By area, the proof text
  shrinks by 2.0% in the book chapters, 2.8% in `MeasureTheory` and 4.1% in `Misc`, before the
  library is paid for.
* **compfiles** saves 83,184 characters in 1,634 proofs across 352 files and pays 42,586 for 304
  macros. The two `Finset` membership simp sets alone (§6) save 9,184. Abstractions used in 2 or
  more files give 0.71 of the 0.98 points.
* **Archive + Counterexamples** behaves like the Mathlib slice. Its 13 macros are local copy-paste
  in a handful of files (`Imo2024Q5`, `Imo2024Q3`, `GrothendieckPower`, `Kuratowski`).

**A third way a macro differs from its text.** M1c found two (wrong slot kind; `have` hygiene).
All 22 compfiles failures are a third one: **notation inside a macro body**. The library imports
only Mathlib's tactic modules, where `ℝ` and `ℤ` are not yet notation, so `(x : ℝ)` in a macro
body is parsed as the identifier `«ℝ»`, which does not resolve at the use site. The compile check
caught every case.

## 5. Census (M4a Stage A)

Run unchanged on the proved theorems of each corpus. The extra number is the median proof length
of the family members, which decides whether Stage B runs.

### Census: Analysis I

1,030 proved theorems; 994 statements in IR; 197 buckets, the largest 100; 18,412 pairs compared. Median proof length of family members: **44** characters (Stage B runs only if ≥ 100).

| breakdown | families | theorems | % theorems | proof chars | % chars |
|---|---:|---:|---:|---:|---:|
| **all families** | 145 | 345 | 33.5 | 56,802 | 16.89 |
| size 2 | 114 | 228 | 22.14 | 41,924 | 12.46 |
| size 3+ | 31 | 117 | 11.36 | 14,878 | 4.42 |
| within one file | 117 | 277 | 26.89 | 45,332 | 13.48 |
| across files | 28 | 68 | 6.6 | 11,470 | 3.41 |
| order-dual pairs | 17 | 34 | 3.3 | 5,307 | 1.58 |
| has a type hole | 25 | 55 | 5.34 | 6,369 | 1.89 |
| has a constant hole | 117 | 284 | 27.57 | 44,161 | 13.13 |
| has a term hole | 47 | 111 | 10.78 | 25,916 | 7.7 |
| no hole (same statement) | 6 | 12 | 1.17 | 2,338 | 0.7 |

Family sizes: 2: 114, 3: 17, 4: 10, 6: 3, 8: 1. Theorems in families of 3 or more: 117 (11.36%).

| size | holes | files | members (first 4) | LGG |
|---:|---|---:|---|---|
| 8 | constant | 2 | `BoundedInterval.set_Ioo`, `BoundedInterval.set_Icc`, `BoundedInterval.set_Ioc`, `BoundedInterval.set_Ico` | `((?1 (?2 x0 x1)) = (?3 x0 x1))` |
| 6 | constant | 1 | `Chapter6.Sequence.add_coe`, `Chapter6.Sequence.mul_coe`, `Chapter6.Sequence.sub_coe`, `Chapter6.Sequence.div_coe` | `((?1 (Chapter6.Sequence.ofNatFun x0) (Chapter6.Sequence.ofNatFun x1)) = (Chapter` |
| 6 | constant | 1 | `Chapter9.mul_func_eval`, `Chapter9.add_func_eval`, `Chapter9.sub_func_eval`, `Chapter9.max_func_eval` | `((?1 x0 x1 x2) = (?1 (x0 x2) (x1 x2)))` |
| 6 | constant | 1 | `Chapter6.Sequence.add_eval`, `Chapter6.Sequence.mul_eval`, `Chapter6.Sequence.sub_eval`, `Chapter6.Sequence.div_eval` | `((Chapter6.Sequence.seq (?1 x0 x1) x2) = (?1 (Chapter6.Sequence.seq x0 x2) (Chap` |
| 4 | constant, term | 1 | `PikhurkoN5.degree_A1`, `PikhurkoN5.degree_B1`, `PikhurkoN5.degree_A2`, `PikhurkoN5.degree_B2` | `((SimpleGraph.degree PikhurkoN5.G (?2 x0)) = ?3)` |
| 4 | constant | 1 | `IsElementary.union`, `IsElementary.inter`, `IsElementary.sdiff`, `IsElementary.symmDiff` | `(IsElementary (?1 x1 x2))` |
| 4 | constant | 1 | `BoundedInterval.Ioo_ne_Ioc`, `BoundedInterval.Ioo_ne_Icc`, `BoundedInterval.Ioo_ne_Ico`, `BoundedInterval.Ioc_ne_Ico` | `((?2 x0 x1) ≠ (?3 x2 x3))` |
| 4 | constant | 1 | `Chapter11.BoundedInterval.join_Ioc_Ioc'`, `Chapter11.BoundedInterval.join_Icc_Ioc'`, `Chapter11.BoundedInterval.join_Ico_Icc'`, `Chapter11.BoundedInterval.join_Ico_Ico'` | `(Chapter11.BoundedInterval.joins' (?1 x0 x2) (?2 x0 x1) (?3 x1 x2))` |

### Census: Archive + Counterexamples

1,348 proved theorems; 1,302 statements in IR; 316 buckets, the largest 92; 16,118 pairs compared. Median proof length of family members: **80.5** characters (Stage B runs only if ≥ 100).

| breakdown | families | theorems | % theorems | proof chars | % chars |
|---|---:|---:|---:|---:|---:|
| **all families** | 127 | 316 | 23.44 | 52,866 | 14.64 |
| size 2 | 98 | 196 | 14.54 | 37,522 | 10.39 |
| size 3+ | 29 | 120 | 8.9 | 15,344 | 4.25 |
| within one file | 122 | 293 | 21.74 | 50,196 | 13.9 |
| across files | 5 | 23 | 1.71 | 2,670 | 0.74 |
| order-dual pairs | 6 | 12 | 0.89 | 834 | 0.23 |
| has a type hole | 7 | 14 | 1.04 | 2,037 | 0.56 |
| has a constant hole | 74 | 195 | 14.47 | 31,241 | 8.65 |
| has a term hole | 79 | 199 | 14.76 | 31,167 | 8.63 |
| no hole (same statement) | 2 | 4 | 0.3 | 1,622 | 0.45 |

Family sizes: 2: 98, 3: 17, 4: 6, 5: 3, 7: 1, 9: 1, 14: 1. Theorems in families of 3 or more: 120 (8.9%).

| size | holes | files | members (first 4) | LGG |
|---:|---|---:|---|---|
| 14 | constant, term | 2 | `Imo2001Q5.Setup.A_ne_B`, `Imo2001Q5.Setup.A_ne_C`, `Imo2001Q5.Setup.B_ne_C`, `Imo2001Q5.Setup.P_ne_B` | `((?2 x6) ≠ (?3 x6))` |
| 9 | constant | 1 | `Imo2019Q2.Imo2019q2Cfg.A₁_ne_B`, `Imo2019Q2.Imo2019q2Cfg.A₂_ne_A`, `Imo2019Q2.Imo2019q2Cfg.A₂_ne_P`, `Imo2019Q2.Imo2019q2Cfg.A₂_ne_B` | `((?1 x6) ≠ (?2 x6))` |
| 7 | constant, term | 1 | `Counterexample.GrothendieckPower.aEnd_cube`, `Counterexample.GrothendieckPower.bEnd_cube`, `Counterexample.GrothendieckPower.aw_cube`, `Counterexample.GrothendieckPower.bw_cube` | `((?1 ^ ?2) = 0)` |
| 5 | term | 1 | `Imo1962Q1.case_0_digits`, `Imo1962Q1.case_1_digits`, `Imo1962Q1.case_2_digits`, `Imo1962Q1.case_3_digits` | `¬(Imo1962Q1.ProblemPredicate' x0 x1)` |
| 5 | constant, term | 1 | `Imo2001Q5.Setup.AQC_eq`, `Imo2001Q5.Setup.PAC_eq`, `Imo2001Q5.Setup.BPC_eq`, `Imo2001Q5.Setup.QBC_eq` | `((EuclideanGeometry.angle (?1 x6) (?2 x6) (Imo2001Q5.Setup.C x6)) = ?3)` |
| 5 | constant | 1 | `Imo2019Q2.Imo2019q2Cfg.A_mem_circumsphere`, `Imo2019Q2.Imo2019q2Cfg.B_mem_circumsphere`, `Imo2019Q2.Imo2019q2Cfg.C_mem_circumsphere`, `Imo2019Q2.Imo2019q2Cfg.A₂_mem_circumsphere` | `((?1 x6) ∈ (Affine.Simplex.circumsphere (Imo2019Q2.Imo2019q2Cfg.triangleABC x6))` |
| 4 | term | 1 | `Imo2024Q2.Condition.ab_add_one_dvd_b_add_one`, `Imo2024Q2.Condition.ab_add_one_dvd_a_pow_large_n_add_b`, `Imo2024Q2.Condition.ab_add_one_dvd_b_pow_large_n_add_a`, `Imo2024Q2.Condition.ab_add_one_dvd_a_pow_large_n_0_add_b` | `(Dvd.dvd ((x0 * x1) + 1) (?1 + ?2))` |
| 4 | constant | 1 | `Imo2019Q2.Imo2019q2Cfg.sbtw_B_A₁_C`, `Imo2019Q2.Imo2019q2Cfg.sbtw_A_B₁_C`, `Imo2019Q2.Imo2019q2Cfg.sbtw_A_A₁_A₂`, `Imo2019Q2.Imo2019q2Cfg.sbtw_B_B₁_B₂` | `(Sbtw Real (?1 x6) (?2 x6) (?3 x6))` |

### Census: compfiles

6,526 proved theorems; 6,406 statements in IR; 760 buckets, the largest 399; 430,710 pairs compared. Median proof length of family members: **103** characters (Stage B runs only if ≥ 100).

| breakdown | families | theorems | % theorems | proof chars | % chars |
|---|---:|---:|---:|---:|---:|
| **all families** | 563 | 1,512 | 23.17 | 452,432 | 10.87 |
| size 2 | 432 | 864 | 13.24 | 308,360 | 7.41 |
| size 3+ | 131 | 648 | 9.93 | 144,072 | 3.46 |
| within one file | 477 | 1,227 | 18.8 | 384,416 | 9.24 |
| across files | 86 | 285 | 4.37 | 68,016 | 1.63 |
| order-dual pairs | 26 | 52 | 0.8 | 12,573 | 0.3 |
| has a type hole | 47 | 142 | 2.18 | 54,787 | 1.32 |
| has a constant hole | 378 | 1,008 | 15.45 | 293,717 | 7.06 |
| has a term hole | 330 | 935 | 14.33 | 269,344 | 6.47 |
| no hole (same statement) | 19 | 40 | 0.61 | 21,030 | 0.51 |

Family sizes: 2: 432, 3: 63, 4: 30, 5: 11, 6: 8, 7: 3, 8: 6, 9: 2, 10: 1, 11: 1, 12: 1, 15: 2, 16: 1, 27: 1, 43: 1. Theorems in families of 3 or more: 648 (9.93%).

| size | holes | files | members (first 4) | LGG |
|---:|---|---:|---|---|
| 43 | term | 1 | `Imo2023P2.Imo2023q2Cfg.B_ne_A`, `Imo2023P2.Imo2023q2Cfg.C_ne_A`, `Imo2023P2.Imo2023q2Cfg.B_ne_C`, `Imo2023P2.Imo2023q2Cfg.S_ne_B` | `(?1 ≠ ?2)` |
| 27 | constant, term | 4 | `Imo2001P5.Setup.A_ne_B`, `Imo2001P5.Setup.A_ne_C`, `Imo2001P5.Setup.B_ne_C`, `Imo2001P5.Setup.P_ne_B` | `((?2 x6) ≠ (?3 x6))` |
| 16 | constant, term | 1 | `Imo2023P2.Imo2023q2Cfg.X_ne_A`, `Imo2023P2.Imo2023q2Cfg.X_ne_S`, `Imo2023P2.Imo2023q2Cfg.X_ne_O`, `Imo2023P2.Imo2023q2Cfg.K'_ne_D` | `(?2 ≠ ?3)` |
| 15 | constant, type | 2 | `Imo2001P1.Imo2001q1Cfg.A_ne_B`, `Imo2001P1.Imo2001q1Cfg.A_ne_C`, `Imo2001P1.Imo2001q1Cfg.C_ne_B`, `Imo2001P1.Imo2001q1Cfg.C_ne_O` | `((?2 x0) ≠ (?3 x0))` |
| 15 | term | 1 | `Usa2012P3.factorization.f23`, `Usa2012P3.factorization.f25`, `Usa2012P3.factorization.f27`, `Usa2012P3.factorization.f35` | `((DFunLike.coe (Nat.factorization ?1) ?2) = 0)` |
| 12 | term | 1 | `Imo2023P2.Imo2023q2Cfg.A_in_Ω`, `Imo2023P2.Imo2023q2Cfg.B_in_Ω`, `Imo2023P2.Imo2023q2Cfg.C_in_Ω`, `Imo2023P2.Imo2023q2Cfg.P_in_Ω` | `(?2 ∈ ?1)` |
| 11 | constant, type | 2 | `Imo2019P2.Imo2019q2Cfg.A₁_ne_B`, `Imo2019P2.Imo2019q2Cfg.A₂_ne_A`, `Imo2019P2.Imo2019q2Cfg.A₂_ne_P`, `Imo2019P2.Imo2019q2Cfg.A₂_ne_B` | `((?2 x6) ≠ (?3 x6))` |
| 10 | constant, term | 2 | `Imo1989P1.A_le_S`, `Usa1990P3.offA1_le`, `Usa1990P3.offA1_le32`, `Usa1990P3.offA2_le32` | `((?2 x0) ≤ ?3)` |

### Census: Euclid–Euler (original)

8 proved theorems, 8 statements in IR; only one pair of statements is in the same bucket, and it
does not generalize. **No families.**

**Comparison with Mathlib** (M4a: 62.58% of theorems in families, 31.11% in families of 3 or more,
7.05% across files). The less curated corpora have far fewer statement families: 33.5%
(*Analysis I*), 23.4% (Archive), 23.2% (compfiles) of theorems are in a family, and 9–11% in
families of 3 or more. Their families are the same kind as Mathlib's, sibling statements in one
file: geometry configurations with dozens of `X_ne_Y` facts, interval kinds, `add`/`mul`/`sub`/`div`
variants of one pointwise fact. Mathlib's families are copies of one statement over different
types; these are copies of one fact over different points of a configuration.

### Stage B on compfiles

Only compfiles qualifies: the median proof of its family members is 103 characters (*Analysis I*
44, Archive 80.5; Euclid–Euler has no families). Stage B ran unchanged
(`scripts/m4a/generalize.py`, `apply.py`, heartbeat budget 400,000), with each general theorem
placed in its host file and the M4a keep rule. The generalizer imports the member files, so the
209 host modules were compiled first.

| outcome (563 families, regrouped into 622 families and subfamilies) | count |
|---|---:|
| no proof of the general statement (even with up to 3 hypotheses) | 533 |
| statement does not anti-unify on `Expr`s (class contexts, hole types) | 56 |
| same statement up to renaming (alias case) | 19 |
| budget exceeded (heartbeats, recursion depth) | 9 |
| **general theorem proved** | **5** |
| kept (saves more than its declaration) | **0** |

**Net saving 0.00%**, as on Mathlib (M4a: 30 proved, 0 kept). The five proved general theorems
each have 2 or 3 sibling members in one file. Examples: `1 < f n m ^ 2 + m ^ 2` from `1 < m`
(by `nlinarith`), a winning-position predicate invariant under a graph automorphism, and
`Disjoint {p} (S \ {p})`. Each saves less than its own statement costs. The biggest families
(43 `X_ne_Y` facts about one IMO 2023 configuration, 27 about IMO 2001 P5) are exactly where no
general proof exists: every member is a different geometric fact with a matching statement shape.
`scripts/m1d/compfiles/m4a-edits.json` is empty, and CI checks it (trivially).

## 6. Top abstractions

The top 20 of each corpus: the kept macros first (their Lean text is exactly what is in
`deprecated/Learned/M1d/`), then the strongest candidates that were not kept, each scored on its own.
"Saved (gross)" is what the proofs lose; "net" subtracts the declaration. For each kept macro,
the list after the Lean text gives the theorems that use it and one before ⇒ after example. All
examples compile in their files.

### Top 20: Analysis I

| # | abstraction | kept? | uses | proofs | files | saved (gross) | declaration | net |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| 1 | `pac_simp_a` | yes | 37 | 13 | 1 | 1381 | 286 | 1095 |
| 2 | `pac_simp_smul_apply3` | yes | 31 | 18 | 3 | 1106 | 314 | 792 |
| 3 | `pac_congr_iff_false` | yes | 12 | 4 | 1 | 576 | 121 | 455 |
| 4 | `pac_simp_toSet` | yes | 8 | 2 | 1 | 584 | 193 | 391 |
| 5 | `pac_apply_tsum_nonneg` | yes | 4 | 2 | 2 | 552 | 253 | 299 |
| 6 | `pac_rw_card_neighborF` | yes | 4 | 4 | 1 | 460 | 192 | 268 |
| 7 | `pac_simp_mem_image` | yes | 15 | 12 | 3 | 542 | 309 | 233 |
| 8 | `pac_calc_card2` | yes | 3 | 3 | 1 | 378 | 189 | 189 |
| 9 | `pac_rw_sum_add_tsum_n` | yes | 6 | 2 | 1 | 312 | 155 | 157 |
| 10 | `pac_simp_zpow_neg` | yes | 4 | 3 | 1 | 212 | 121 | 91 |
| 11 | `pac_let_ENNReal` | yes | 7 | 5 | 2 | 217 | 134 | 83 |
| 12 | `pac_simp_mem_Icc` | yes | 13 | 7 | 1 | 377 | 296 | 81 |
| 13 | `pac_ext` | yes | 7 | 7 | 1 | 203 | 132 | 71 |
| 14 | `pac_simp_mem_inter_iff5` | yes | 3 | 2 | 1 | 210 | 148 | 62 |
| 15 | `pac_simp_length3` | yes | 4 | 4 | 1 | 224 | 165 | 59 |
| 16 | `pac_simp_mem_Icc3` | yes | 8 | 2 | 1 | 144 | 87 | 57 |
| 17 | `pac_congr_eq_symm_apply` | yes | 4 | 3 | 1 | 180 | 126 | 54 |
| 18 | `pac_by_contr_Not` | yes | 12 | 10 | 7 | 145 | 101 | 44 |
| 19 | `pac_simp_toFormal` | yes | 4 | 4 | 1 | 136 | 100 | 36 |
| 20 | `pac__sub` | yes | 2 | 2 | 1 | 244 | 212 | 32 |

```lean
-- 1
syntax "pac_simp_a" (" [" (Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| pac_simp_a $[[$xs,*]]? $[$loc]?) =>
    `(tactic| simp only [BoundedInterval.a, BoundedInterval.b, $(xs.getD ⟨#[]⟩),*] $[$loc]?)
-- 2
syntax "pac_simp_smul_apply3" (" [" (Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| pac_simp_smul_apply3 $[[$xs,*]]? $[$loc]?) =>
    `(tactic| simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, $(xs.getD ⟨#[]⟩),*] $[$loc]?)
-- 3
macro "pac_congr_iff_false" : tactic => `(tactic| (
    congr; ext; simp [-iff_false]
    simp_rw [←Equiv.eq_symm_apply VEquiv]))
-- 4
macro "pac_simp_toSet" x₁:ident x₂:ident x₃:ident : tactic => `(tactic| (
    simp [BoundedInterval.toSet, $x₁:ident] at $x₂:ident $x₃:ident
    simp [BoundedInterval.length]
    left
    rw [abs_sub_le_iff]))
-- 5
macro "pac_apply_tsum_nonneg" x₁:ident x₂:ident : tactic => `(tactic| (
    apply tsum_nonneg
    intro $x₁:ident
    exact EReal.coe_nonneg.mpr (by
      unfold Box.volume
      apply Finset.prod_nonneg
      intro $x₂:ident _
      unfold BoundedInterval.length
      exact le_max_right _ _)))
-- 6
macro "pac_rw_card_neighborF" : tactic => `(tactic| (
    rw [←G.card_neighborFinset_eq_degree, ←Finset.card_image_of_injective _ VEquiv.injective]
    simp_rw [←Finset.card_toLeft_add_card_toRight]))
-- 7
syntax "pac_simp_mem_image" (" [" (Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| pac_simp_mem_image $[[$xs,*]]? $[$loc]?) =>
    `(tactic| simp only [Finset.mem_image, Finset.mem_univ, true_and, $(xs.getD ⟨#[]⟩),*] $[$loc]?)
-- 8
macro "pac_calc_card2" : tactic => `(tactic| (
    calc
      _ = Finset.card (Finset.univ : Finset Unit) := by
        congr; ext; simp
        simp_rw [←Equiv.eq_symm_apply VEquiv]
        simp [VEquiv]
      _ = 1 := by simp))
-- 9
macro "pac_rw_sum_add_tsum_n" x₁:ident x₂:ident : tactic => `(tactic| (
    rw [← Summable.sum_add_tsum_nat_add ($x₁ + 1) $x₂, Finset.sum_range_succ]
    congr 1))
-- 10
macro "pac_simp_zpow_neg" : tactic => `(tactic| (simp only [zpow_neg, ← sub_div]; norm_cast; simp [add_sub_cancel_left]))
-- 11
macro "pac_let_ENNReal" x₁:ident x₂:ident x₃:ident : tactic => `(tactic| let $x₁ : ℕ → ENNReal := fun $x₂ => ENNReal.ofReal ($x₃ $x₂))
-- 12
syntax "pac_simp_mem_Icc" (" [" (Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| pac_simp_mem_Icc $[[$xs,*]]? $[$loc]?) =>
    `(tactic| simp only [BoundedInterval.toSet, Set.mem_Icc, $(xs.getD ⟨#[]⟩),*] $[$loc]?)
-- 13
macro "pac_ext" x₁:ident x₂:ident : tactic => `(tactic| (
    ext $x₁:ident; rfl
    by_cases $x₂:ident:$x₁:ident ≥ 0 <;> simp [$x₂:ident]))
-- 14
macro "pac_simp_mem_inter_iff5" : tactic => `(tactic| simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and])
-- 15
macro "pac_simp_length3" x₁:ident x₂:ident x₃:ident : tactic => `(tactic| simp [α_length, show $x₁ ≤ $x₂ by grind, show $x₂ ≤ $x₃ by grind, show $x₁ ≤ $x₃ by grind])
-- 16
macro "pac_simp_mem_Icc3" : tactic => `(tactic| (
    simp only [Set.mem_Icc]
    constructor))
-- 17
macro "pac_congr_eq_symm_apply" : tactic => `(tactic| (
    congr; ext; simp
    simp_rw [←Equiv.eq_symm_apply VEquiv]
    simp [VEquiv]))
-- 18
macro "pac_by_contr_Not" x₁:ident : tactic => `(tactic| (
    by_contra $x₁:ident
    push Not at $x₁:ident))
-- 19
macro "pac_simp_toFormal" : tactic => `(tactic| simp [toFormal, AddMonoidAlgebra.single_mul_single])
-- 20
macro "pac__sub" x₁:ident x₂:ident x₃:ident : tactic => `(tactic| (
    . convert tendsto_const_nhds.sub ($x₁ := sSup $x₂) ($x₃ := 0) _; simp
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    . exact tendsto_const_nhds))
```

* `pac_simp_a`: `BoundedInterval.bisect_fst_eq_endpoints`, `BoundedInterval.bisect_fst_eq_snd_shift`, `BoundedInterval.bisect_fst_length`, `BoundedInterval.bisect_snd_eq_endpoints`, `BoundedInterval.bisect_snd_length`, `BoundedInterval.midpoint_eq_a_add_half_length`, `Box.BoundedInterval.exists_points_with_diff`, `Box.inflate` …
  * Analysis.MeasureTheory.Section_1_2_1, `BoundedInterval.bisect_fst_length`: `simp only [BoundedInterval.a, BoundedInterval.b]` ⇒ `pac_simp_a`
* `pac_simp_smul_apply3`: `ComplexSimpleFunction.conj`, `ComplexSimpleFunction.im`, `ComplexSimpleFunction.indicator`, `ComplexSimpleFunction.re`, `ComplexSimpleFunction.smul`, `ComplexStepFunction.add`, `ComplexStepFunction.smul`, `RealSimpleFunction.DisjointRepr.eq_sum_atomValue_indicator` …
  * Analysis.MeasureTheory.Section_1_3_1, `UnsignedSimpleFunction.smul`: `simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]` ⇒ `pac_simp_smul_apply3`
* `pac_congr_iff_false`: `PikhurkoN5.degree_A1`, `PikhurkoN5.degree_A2`, `PikhurkoN5.degree_B1`, `PikhurkoN5.degree_B2`
  * Analysis.Misc.erdos_613, `PikhurkoN5.degree_A1`: `congr; ext; simp [-iff_false] simp_rw [←Equiv.eq_symm_apply VEquiv]` ⇒ `pac_congr_iff_false`
* `pac_simp_toSet`: `Box.diameter_nonneg`, `Box.dist_le_diameter`
  * Analysis.MeasureTheory.Section_1_2_1, `Box.diameter_nonneg`: `simp [BoundedInterval.toSet, h_side] at hy_i hz_i simp [BoundedInterval.length] left rw [abs_sub_le_iff]` ⇒ `pac_simp_toSet h_side hy_i hz_i`
* `pac_apply_tsum_nonneg`: `Countable.Lebesgue_measure`, `Lebesgue_outer_measure.exists_cover_close`
  * Analysis.MeasureTheory.Section_1_2_0, `Countable.Lebesgue_measure`: `apply tsum_nonneg intro n exact EReal.coe_nonneg.mpr (by unfold Box.volume apply Finset.prod_nonneg intro i _ unfold` ⇒ `pac_apply_tsum_nonneg n i`
* `pac_rw_card_neighborF`: `PikhurkoN5.degree_A1`, `PikhurkoN5.degree_A2`, `PikhurkoN5.degree_B1`, `PikhurkoN5.degree_B2`
  * Analysis.Misc.erdos_613, `PikhurkoN5.degree_A1`: `rw [←G.card_neighborFinset_eq_degree, ←Finset.card_image_of_injective _ VEquiv.injective] simp_rw [←Finset.card_toLeft_add_card_toRight]` ⇒ `pac_rw_card_neighborF`
* `pac_simp_mem_image`: `Box.sdiff`, `Box.shrink_to_closed`, `Box.subdivide_diameter_bound`, `Box.subdivide_iter_covers`, `Box.subdivide_iter_side_grid`, `Box.subdivide_iter_side_length`, `Box.subdivide_one_step_nonempty`, `Box.subdivide_side_is_Icc` …
  * Analysis.MeasureTheory.Section_1_1_1, `Box.sdiff`: `simp only [Set.mem_sdiff, Box.mem_toSet, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop]` ⇒ `pac_simp_mem_image [Set.mem_sdiff, Box.mem_toSet, Set.mem_iUnion, exists_prop]`
* `pac_calc_card2`: `PikhurkoN5.degree_A1`, `PikhurkoN5.degree_A2`, `PikhurkoN5.degree_B1`
  * Analysis.Misc.erdos_613, `PikhurkoN5.degree_A1`: `calc _ = Finset.card (Finset.univ : Finset Unit) := by congr; ext; simp simp_rw [←Equiv.eq_symm_apply VEquiv] simp [VEquiv` ⇒ `pac_calc_card2`
* `pac_rw_sum_add_tsum_n`: `Remark_1_3_10.binaryToTernary_lt_of_digit_lt`, `Remark_1_3_10.ternary_02_expansion_unique`
  * Analysis.MeasureTheory.Section_1_3_2, `Remark_1_3_10.binaryToTernary_lt_of_digit_lt`: `rw [← Summable.sum_add_tsum_nat_add (k + 1) hsum_x, Finset.sum_range_succ] congr 1` ⇒ `pac_rw_sum_add_tsum_n k hsum_x`
* `pac_simp_zpow_neg`: `DyadicCube.isCube`, `DyadicCube.sidelength`, `dyadicCubeLargerNotInSmaller`
  * Analysis.MeasureTheory.Section_1_2_1, `DyadicCube.isCube`: `simp only [zpow_neg, ← sub_div]; norm_cast; simp [add_sub_cancel_left]` ⇒ `pac_simp_zpow_neg`
* `pac_let_ENNReal`: `EReal.coe_tsum_of_nonneg`, `EReal.finset_sum_le_tsum`, `EReal.tsum_add_le_of_nonneg_pointwise`, `EReal.tsum_le_coe_tsum_of_forall_le`, `EReal.tsum_le_of_sum_range_le`
  * Analysis.MeasureTheory.Section_1_2_1, `EReal.tsum_le_of_sum_range_le`: `let g : ℕ → ENNReal := fun n => ENNReal.ofReal (f n)` ⇒ `pac_let_ENNReal g n f`
* `pac_simp_mem_Icc`: `Box.inflate`, `Box.shrink_to_closed`, `DyadicCube.cover_univ`, `DyadicCube.nesting`, `IsOpen.exists_dyadic_cube_subset`, `dyadicCubeContaining_mem`, `dyadicCubeLargerNotInSmaller`
  * Analysis.MeasureTheory.Section_1_2_1, `Box.inflate`: `simp only [BoundedInterval.toSet, hside, Set.mem_Icc] at hxi ⊢` ⇒ `pac_simp_mem_Icc [hside] at hxi ⊢`
* `pac_ext`: `Chapter6.Sequence.add_coe`, `Chapter6.Sequence.div_coe`, `Chapter6.Sequence.inv_coe`, `Chapter6.Sequence.max_coe`, `Chapter6.Sequence.min_coe`, `Chapter6.Sequence.mul_coe`, `Chapter6.Sequence.sub_coe`
  * Analysis.Section_6_1, `Chapter6.Sequence.add_coe`: `ext n; rfl by_cases h:n ≥ 0 <;> simp [h]` ⇒ `pac_ext n h`
* `pac_simp_mem_inter_iff5`: `DyadicCube.almost_disjoint_same_scale`, `DyadicCube.nesting`
  * Analysis.MeasureTheory.Section_1_2_1, `DyadicCube.almost_disjoint_same_scale`: `simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]` ⇒ `pac_simp_mem_inter_iff5`
* `pac_simp_length3`: `Chapter11.BoundedInterval.join_Icc_Ioc'`, `Chapter11.BoundedInterval.join_Ico_Icc'`, `Chapter11.BoundedInterval.join_Ico_Ico'`, `Chapter11.BoundedInterval.join_Ioc_Ioc'`
  * Analysis.Section_11_8, `Chapter11.BoundedInterval.join_Icc_Ioc'`: `simp [α_length, show a ≤ b by grind, show b ≤ c by grind, show a ≤ c by grind]` ⇒ `pac_simp_length3 a b c`
* `pac_simp_mem_Icc3`: `BoundedInterval.mem_bisect_fst_iff`, `BoundedInterval.mem_bisect_snd_iff`
  * Analysis.MeasureTheory.Section_1_2_1, `BoundedInterval.mem_bisect_snd_iff`: `simp only [Set.mem_Icc] constructor` ⇒ `pac_simp_mem_Icc3`
* `pac_congr_eq_symm_apply`: `PikhurkoN5.degree_A1`, `PikhurkoN5.degree_A2`, `PikhurkoN5.degree_B1`
  * Analysis.Misc.erdos_613, `PikhurkoN5.degree_A1`: `congr; ext; simp simp_rw [←Equiv.eq_symm_apply VEquiv] simp [VEquiv]` ⇒ `pac_congr_eq_symm_apply`
* `pac_by_contr_Not`: `Box.sdiff`, `EReal.le_of_forall_pos_le_add'`, `IsOpen.eq_union_boxes`, `Lebesgue_outer_measure.exists_cover_close`, `PikhurkoN5.exists_block_receives_at_least_6_red`, `Remark_1_3_10.binaryDigit_first_diff`, `Remark_1_3_10.binaryToTernary_exists`, `Remark_1_3_10.ternary_02_expansion_unique` …
  * Analysis.MeasureTheory.Section_1_1_1, `Box.sdiff`: `by_contra hc push Not at hc` ⇒ `pac_by_contr_Not hc`
* `pac_simp_toFormal`: `UnitsSystem.Scalar.toFormal_hDiv`, `UnitsSystem.Scalar.toFormal_hDiv'`, `UnitsSystem.Scalar.toFormal_hMul`, `UnitsSystem.Scalar.toFormal_smul`
  * Analysis.Misc.UnitsSystem, `UnitsSystem.Scalar.toFormal_smul`: `simp [toFormal, AddMonoidAlgebra.single_mul_single]` ⇒ `pac_simp_toFormal`
* `pac__sub`: `Chapter8.exist_tendsTo_sup`, `Chapter8.exist_tendsTo_sup_of_closed`
  * Analysis.Section_8_4, `Chapter8.exist_tendsTo_sup`: `. convert tendsto_const_nhds.sub (a := sSup E) (b := 0) _; simp exact tendsto_one_div_add_atTop_nhds_zero_nat . exact tendsto_const_nhds` ⇒ `pac__sub a E b`

Compile loop: round 1: 31 macros, 106 files compiled, 0 rewritten proofs failed. Reverted in all: 0.


### Top 20: Archive + Counterexamples

| # | abstraction | kept? | uses | proofs | files | saved (gross) | declaration | net |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| 1 | `pac_simp_reflect` | yes | 3 | 3 | 1 | 351 | 197 | 154 |
| 2 | `pac_revert_imp_false` | yes | 3 | 3 | 1 | 297 | 187 | 110 |
| 3 | `pac__monsterCells` | yes | 2 | 2 | 1 | 282 | 223 | 59 |
| 4 | `pac_simp_mk_one` | yes | 2 | 2 | 1 | 314 | 261 | 53 |
| 5 | `pac_simp_cyclotomic_pri27` | yes | 3 | 3 | 1 | 192 | 146 | 46 |
| 6 | `pac_simp_play` | yes | 2 | 2 | 1 | 238 | 193 | 45 |
| 7 | `pac_have_theta` | yes | 2 | 2 | 1 | 294 | 254 | 40 |
| 8 | `pac_simp_mem_filter` | yes | 12 | 5 | 1 | 327 | 303 | 24 |
| 9 | `pac_rw_theClosedSix7` | yes | 2 | 2 | 1 | 210 | 199 | 11 |
| 10 | `pac_rw_aA` | yes | 2 | 2 | 1 | 110 | 105 | 5 |
| 11 | `pac_rw_bA` | yes | 2 | 2 | 1 | 110 | 105 | 5 |
| 12 | `pac_rw_degree_one` | yes | 2 | 2 | 1 | 148 | 143 | 5 |
| 13 | `pac_obtain` | yes | 4 | 4 | 2 | 94 | 92 | 2 |
| 14 | `simp only [MonsterData.reflect, Function.Embedding.coeFn_mk, Function.comp_apply, ← Fin.re` | no: its uses overlap a kept abstraction, or failed to compile | 3 | 3 | 1 | 330 | 179 | 151 |
| 15 | `simp only [MonsterData.reflect, Function.Embedding.coeFn_mk, Function.comp_apply, ← Fin.re` | no: its uses overlap a kept abstraction, or failed to compile | 3 | 3 | 1 | 279 | 162 | 117 |
| 16 | `simp only [imp_false, not_le, Finset.one_lt_card_iff, Finset.mem_filter, Finset.mem_Ico, n` | no: its uses overlap a kept abstraction, or failed to compile | 3 | 3 | 1 | 276 | 167 | 109 |
| 17 | `refine .inl ?_ simp only [MonsterData.monsterCells, Set.mem_range, Prod.mk.injEq, Fin.ext_` | no: its uses overlap a kept abstraction, or failed to compile | 2 | 2 | 1 | 266 | 227 | 39 |
| 18 | `revert h1 simp only [imp_false, not_le, Finset.one_lt_card_iff, Finset.mem_filter, Finset.` | no: its uses overlap a kept abstraction, or failed to compile | 2 | 2 | 1 | 256 | 231 | 25 |
| 19 | `refine .inl ?_ simp only [MonsterData.monsterCells, Set.mem_range, Prod.mk.injEq, Fin.ext_` | no: its uses overlap a kept abstraction, or failed to compile | 2 | 2 | 1 | 256 | 224 | 32 |
| 20 | `simp only [MonsterData.monsterCells, Set.mem_range, Prod.mk.injEq, Fin.ext_iff, EmbeddingL` | no: its uses overlap a kept abstraction, or failed to compile | 2 | 2 | 1 | 248 | 201 | 47 |

```lean
-- 1
macro "pac_simp_reflect" x₁:ident : tactic => `(tactic| (
    simp only [MonsterData.reflect, Function.Embedding.coeFn_mk, Function.comp_apply,
      ← Fin.rev_last, Fin.rev_inj]
    rw [Fin.ext_iff]
    exact $x₁))
-- 2
macro "pac_revert_imp_false" x₁:ident : tactic => `(tactic| (
    revert $x₁
    simp only [imp_false, not_le, Finset.one_lt_card_iff, Finset.mem_filter, Finset.mem_Ico, ne_eq,
      exists_and_left]))
-- 3
macro "pac__monsterCells" x₁:ident : tactic => `(tactic| (
    · refine .$x₁ ?_
      simp only [MonsterData.monsterCells, Set.mem_range, Prod.mk.injEq, Fin.ext_iff,
        EmbeddingLike.apply_eq_iff_eq, exists_eq_right, coe_coe_row1]
      lia))
-- 4
macro "pac_simp_mk_one" x₁:ident x₂:ident x₃:ident : tactic => `(tactic| (
    simp only [Fin.mk_one, Prod.mk.injEq, Fin.ext_iff, Fin.val_one, OfNat.one_ne_ofNat,
      and_true, or_false]
    have $x₁ : 1 ≤ $x₂ := by lia
    rw [$x₃ (le_refl _) $x₁, ← ne_eq, ← Fin.val_ne_iff]))
-- 5
macro "pac_simp_cyclotomic_pri27" : tactic => `(tactic| simp only [cyclotomic_prime, sum_range_succ, range_one, sum_singleton, pow_zero, pow_one])
-- 6
macro "pac_simp_play" x₁:ident : tactic => `(tactic| (
    simp only [play, Fin.snoc, lt_self_iff_false, ↓reduceDIte, Nat.reduceAdd, cast_eq,
      Nat.succ_eq_add_one]
    congr
    refine funext fun $x₁ ↦ ?_))
-- 7
macro "pac_have_theta" x₁:ident x₂:ident x₃:ident : tactic => `(tactic| (
    have $x₁ ($x₂ : ℕ) ($x₃ : 2 ≤ $x₂) : theta ^ $x₂ = 0 := pow_eq_zero_of_le $x₃ theta_sq
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, lambda_eq_one_add_theta]))
-- 8
syntax "pac_simp_mem_filter" (" [" (Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| pac_simp_mem_filter $[[$xs,*]]? $[$loc]?) =>
    `(tactic| simp only [Finset.mem_filter, Finset.mem_range, $(xs.getD ⟨#[]⟩),*] $[$loc]?)
-- 9
macro "pac_rw_theClosedSix7" x₁:ident : tactic => `(tactic| (
    rw [theClosedSix, kckckc_fourteenSet, kckck_fourteenSet,
      kckc_fourteenSet, kck_fourteenSet, kc_fourteenSet, k_fourteenSet] at $x₁:ident))
-- 10
macro "pac_rw_aA" : tactic => `(tactic| rw [show aA = a • (1 : A) from Algebra.algebraMap_eq_smul_one a])
-- 11
macro "pac_rw_bA" : tactic => `(tactic| rw [show bA = b • (1 : A) from Algebra.algebraMap_eq_smul_one b])
-- 12
macro "pac_rw_degree_one" : tactic => `(tactic| (
    rw [degree_one, degree_add_eq_left_of_degree_lt]
    · simp_rw [degree_X_pow, Nat.cast_pos]
      lia))
-- 13
macro "pac_obtain" x₁:ident : tactic => `(tactic| (obtain _ | ⟨_, $x₁⟩ := $x₁; rotate_left))
-- 14 (not kept)
macro "pac_simp_reflect2" : tactic => `(tactic| (
    simp only [MonsterData.reflect, Function.Embedding.coeFn_mk, Function.comp_apply,
      ← Fin.rev_last, Fin.rev_inj]
    rw [Fin.ext_iff]))
-- 15 (not kept)
macro "pac_simp_reflect6" : tactic => `(tactic| (
    simp only [MonsterData.reflect, Function.Embedding.coeFn_mk, Function.comp_apply,
      ← Fin.rev_last, Fin.rev_inj]))
-- 16 (not kept)
macro "pac_simp_imp_false26" : tactic => `(tactic| (
    simp only [imp_false, not_le, Finset.one_lt_card_iff, Finset.mem_filter, Finset.mem_Ico, ne_eq,
      exists_and_left]))
-- 17 (not kept)
macro "pac_refine_monsterCells" x₁:ident : tactic => `(tactic| (
    refine .$x₁ ?_
    simp only [MonsterData.monsterCells, Set.mem_range, Prod.mk.injEq, Fin.ext_iff,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right, coe_coe_row1]
    lia))
-- 18 (not kept)
macro "pac_revert_imp_false2" x₁:ident x₂:ident : tactic => `(tactic| (
    revert $x₁
    simp only [imp_false, not_le, Finset.one_lt_card_iff, Finset.mem_filter, Finset.mem_Ico, ne_eq,
      exists_and_left]
    simp only [Finset.mem_Ico] at $x₂))
-- 19 (not kept)
macro "pac_refine_monsterCells2" x₁:ident : tactic => `(tactic| (
    refine .$x₁ ?_
    simp only [MonsterData.monsterCells, Set.mem_range, Prod.mk.injEq, Fin.ext_iff,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right, coe_coe_row1]))
-- 20 (not kept)
macro "pac_simp_monsterCells" : tactic => `(tactic| (
    simp only [MonsterData.monsterCells, Set.mem_range, Prod.mk.injEq, Fin.ext_iff,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right, coe_coe_row1]
    lia))
```

* `pac_simp_reflect`: `Imo2024Q5.winningStrategy_play_one_eq_none_or_play_two_eq_none_of_edge_N`, `Imo2024Q5.winningStrategy_play_one_of_edge_N`, `Imo2024Q5.winningStrategy_play_two_of_edge_N`
  * Archive.Imo.Imo2024Q5, `Imo2024Q5.winningStrategy_play_one_of_edge_N`: `simp only [MonsterData.reflect, Function.Embedding.coeFn_mk, Function.comp_apply, ← Fin.rev_last, Fin.rev_inj] rw [Fin.ext_iff] exact hc₁N` ⇒ `pac_simp_reflect hc₁N`
* `pac_revert_imp_false`: `Imo2024Q3.Condition.apply_add_p_eq`, `Imo2024Q3.Condition.p_apply_sub_two_le_p_apply`, `Imo2024Q3.Condition.p_le_two_mul_k`
  * Archive.Imo.Imo2024Q3, `Imo2024Q3.Condition.apply_add_p_eq`: `revert h1 simp only [imp_false, not_le, Finset.one_lt_card_iff, Finset.mem_filter, Finset.mem_Ico, ne_eq, exists_and_left]` ⇒ `pac_revert_imp_false h1`
* `pac__monsterCells`: `Imo2024Q5.path1_firstMonster_of_not_edge`, `Imo2024Q5.path2_firstMonster_of_not_edge`
  * Archive.Imo.Imo2024Q5, `Imo2024Q5.path1_firstMonster_of_not_edge`: `· refine .inl ?_ simp only [MonsterData.monsterCells, Set.mem_range, Prod.mk.injEq, Fin.ext_iff, EmbeddingLike.apply_eq_iff_eq, exists_eq_right, coe_c` ⇒ `pac__monsterCells inl`
* `pac_simp_mk_one`: `Imo2024Q5.path1_firstMonster_of_not_edge`, `Imo2024Q5.path2_firstMonster_of_not_edge`
  * Archive.Imo.Imo2024Q5, `Imo2024Q5.path1_firstMonster_of_not_edge`: `simp only [Fin.mk_one, Prod.mk.injEq, Fin.ext_iff, Fin.val_one, OfNat.one_ne_ofNat, and_true, or_false] have hN' : 1 ≤ N := by lia rw [m.mk_` ⇒ `pac_simp_mk_one hN' N m.mk_mem_monsterCells_iff_of_le`
* `pac_simp_cyclotomic_pri27`: `Counterexample.cyclotomic_3`, `Counterexample.cyclotomic_5`, `Counterexample.cyclotomic_7`
  * Counterexamples.Cyclotomic105, `Counterexample.cyclotomic_3`: `simp only [cyclotomic_prime, sum_range_succ, range_one, sum_singleton, pow_zero, pow_one]` ⇒ `pac_simp_cyclotomic_pri27`
* `pac_simp_play`: `Imo2024Q5.Strategy.play_one`, `Imo2024Q5.Strategy.play_two`
  * Archive.Imo.Imo2024Q5, `Imo2024Q5.Strategy.play_one`: `simp only [play, Fin.snoc, lt_self_iff_false, ↓reduceDIte, Nat.reduceAdd, cast_eq, Nat.succ_eq_add_one] congr refine funext fun i ↦ ?_` ⇒ `pac_simp_play i`
* `pac_have_theta`: `Counterexample.GrothendieckPower.geom_sum_eight`, `Counterexample.GrothendieckPower.geom_sum_four`
  * Counterexamples.GrothendieckPower, `Counterexample.GrothendieckPower.geom_sum_four`: `have ht (k : ℕ) (hk : 2 ≤ k) : theta ^ k = 0 := pow_eq_zero_of_le hk theta_sq simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, lambda_eq_one` ⇒ `pac_have_theta ht k hk`
* `pac_simp_mem_filter`: `Imo2024Q3.Condition.apply_add_one_eq_card_small_le_card_eq`, `Imo2024Q3.Condition.apply_add_one_lt_of_apply_eq`, `Imo2024Q3.Condition.apply_eq_card_small_le_card_eq_of_small`, `Imo2024Q3.Condition.empty_consecutive_apply_ge_M`, `Imo2024Q3.Condition.exists_apply_sub_two_eq_of_apply_eq`
  * Archive.Imo.Imo2024Q3, `Imo2024Q3.Condition.apply_add_one_lt_of_apply_eq`: `simp only [Finset.mem_filter, Finset.mem_range, lt_add_iff_pos_right, and_true]` ⇒ `pac_simp_mem_filter [lt_add_iff_pos_right, and_true]`
* `pac_rw_theClosedSix7`: `Topology.ClosureCompl.nonempty_of_mem_theClosedSix_fourteenSet`, `Topology.ClosureCompl.not_eq_univ_of_mem_theClosedSix_fourteenSet`
  * Archive.Examples.Kuratowski, `Topology.ClosureCompl.nonempty_of_mem_theClosedSix_fourteenSet`: `rw [theClosedSix, kckckc_fourteenSet, kckck_fourteenSet, kckc_fourteenSet, kck_fourteenSet, kc_fourteenSet, k_fourteenSet] at h` ⇒ `pac_rw_theClosedSix7 h`
* `pac_rw_aA`: `a₁_smul`, `right_aA`
  * Counterexamples.GrothendieckPower, `right_aA`: `rw [show aA = a • (1 : A) from Algebra.algebraMap_eq_smul_one a]` ⇒ `pac_rw_aA`
* `pac_rw_bA`: `b₁_smul`, `right_bA`
  * Counterexamples.GrothendieckPower, `right_bA`: `rw [show bA = b • (1 : A) from Algebra.algebraMap_eq_smul_one b]` ⇒ `pac_rw_bA`
* `pac_rw_degree_one`: `Imo2002Q3.monic_denompol`, `Imo2002Q3.monic_numerpol`
  * Archive.Imo.Imo2002Q3, `Imo2002Q3.monic_numerpol`: `rw [degree_one, degree_add_eq_left_of_degree_lt] · simp_rw [degree_X_pow, Nat.cast_pos] lia` ⇒ `pac_rw_degree_one`
* `pac_obtain`: `Topology.ClosureCompl.IsObtainable.mem_theFourteen`, `Topology.ClosureCompl.isClosed_of_mem_theClosedSix`, `Topology.ClosureCompl.nonempty_of_mem_theClosedSix_fourteenSet`, `Topology.ClosureCompl.not_eq_univ_of_mem_theClosedSix_fourteenSet`
  * Archive.Examples.Kuratowski, `Topology.ClosureCompl.isClosed_of_mem_theClosedSix`: `obtain _ \| ⟨_, h⟩ := h; rotate_left` ⇒ `pac_obtain h`

Compile loop: round 1: 13 macros, 118 files compiled, 0 rewritten proofs failed. Reverted in all: 0.


### Top 20: compfiles

| # | abstraction | kept? | uses | proofs | files | saved (gross) | declaration | net |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| 1 | `pac_simp_mem_insert` | yes | 161 | 77 | 36 | 5089 | 307 | 4782 |
| 2 | `pac_simp_mem_filter3` | yes | 134 | 70 | 30 | 4716 | 314 | 4402 |
| 3 | `pac_by_contr_Not` | yes | 188 | 143 | 91 | 1670 | 101 | 1569 |
| 4 | `pac_simp_mem_filter4` | yes | 65 | 45 | 20 | 1703 | 305 | 1398 |
| 5 | `pac_apply_sum_congr2` | yes | 99 | 66 | 33 | 1386 | 102 | 1284 |
| 6 | `pac_` | yes | 98 | 54 | 30 | 1078 | 80 | 998 |
| 7 | `pac_apply_sum_congr4` | yes | 23 | 15 | 10 | 920 | 160 | 760 |
| 8 | `pac__update2` | yes | 4 | 2 | 1 | 1108 | 408 | 700 |
| 9 | `pac_rw_cospherical_if2` | yes | 7 | 7 | 1 | 826 | 216 | 610 |
| 10 | `pac_rw_mem_range` | yes | 80 | 57 | 31 | 640 | 91 | 549 |
| 11 | `pac_simp_mem_insert_iff` | yes | 29 | 23 | 17 | 847 | 317 | 530 |
| 12 | `pac_rw_disjoint_left` | yes | 58 | 49 | 32 | 638 | 125 | 513 |
| 13 | `pac_simp_mem_attach7` | yes | 14 | 2 | 2 | 844 | 339 | 505 |
| 14 | `pac_rw_mem_filter3` | yes | 9 | 3 | 1 | 720 | 215 | 505 |
| 15 | `pac_simp_mem_filter9` | yes | 37 | 26 | 10 | 784 | 300 | 484 |
| 16 | `pac_apply_sum_congr3` | yes | 47 | 33 | 23 | 564 | 113 | 451 |
| 17 | `pac_rw_mem_insert` | yes | 25 | 17 | 14 | 672 | 258 | 414 |
| 18 | `pac_rw3` | yes | 53 | 48 | 44 | 517 | 103 | 414 |
| 19 | `pac__inl` | yes | 79 | 44 | 28 | 474 | 67 | 407 |
| 20 | `pac_rw_mem_image` | yes | 61 | 44 | 23 | 488 | 91 | 397 |

```lean
-- 1
syntax "pac_simp_mem_insert" (" [" (Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| pac_simp_mem_insert $[[$xs,*]]? $[$loc]?) =>
    `(tactic| simp only [Finset.mem_insert, Finset.mem_singleton, $(xs.getD ⟨#[]⟩),*] $[$loc]?)
-- 2
syntax "pac_simp_mem_filter3" (" [" (Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| pac_simp_mem_filter3 $[[$xs,*]]? $[$loc]?) =>
    `(tactic| simp only [Finset.mem_filter, Finset.mem_univ, true_and, $(xs.getD ⟨#[]⟩),*] $[$loc]?)
-- 3
macro "pac_by_contr_Not" x₁:ident : tactic => `(tactic| (
    by_contra $x₁:ident
    push Not at $x₁:ident))
-- 4
syntax "pac_simp_mem_filter4" (" [" (Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| pac_simp_mem_filter4 $[[$xs,*]]? $[$loc]?) =>
    `(tactic| simp only [Finset.mem_filter, Finset.mem_range, $(xs.getD ⟨#[]⟩),*] $[$loc]?)
-- 5
macro "pac_apply_sum_congr2" x₁:ident : tactic => `(tactic| (
    apply Finset.sum_congr rfl
    intro $x₁ _))
-- 6
macro "pac_" x₁:ident x₂:ident : tactic => `(tactic| (
    · exact $x₁
    · exact $x₂))
-- 7
macro "pac_apply_sum_congr4" x₁:ident x₂:ident : tactic => `(tactic| (
    apply Finset.sum_congr rfl
    intro $x₁:ident $x₂:ident
    rw [Finset.mem_range] at $x₂:ident))
-- 8
macro "pac__update2" x₁:ident x₂:ident : tactic => `(tactic| (
    · intro $x₁ _
      calc Function.update (Function.update $x₁ $x₂ (!$x₁ $x₂)) $x₂ (!Function.update $x₁ $x₂ (!$x₁ $x₂) $x₂)
          = Function.update (Function.update $x₁ $x₂ (!$x₁ $x₂)) $x₂ ($x₁ $x₂) := by
            rw [Function.update_self, Bool.not_not]
        _ = Function.update $x₁ $x₂ ($x₁ $x₂) := Function.update_idem _ _ _
        _ = $x₁ := Function.update_eq_self $x₂ $x₁))
-- 9
macro "pac_rw_cospherical_if2" x₁:ident : tactic => `(tactic| (
    rw [EuclideanGeometry.cospherical_iff_exists_sphere]
    use $x₁:ident
    repeat rw [Set.insert_subset_iff]
    rw [Set.singleton_subset_iff]
    constructorm* _ ∧ _))
-- 10
macro "pac_rw_mem_range" x₁:ident : tactic => `(tactic| rw [Finset.mem_range] at $x₁:ident)
-- 11
syntax "pac_simp_mem_insert_iff" (" [" (Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| pac_simp_mem_insert_iff $[[$xs,*]]? $[$loc]?) =>
    `(tactic| simp only [Set.mem_insert_iff, Set.mem_singleton_iff, $(xs.getD ⟨#[]⟩),*] $[$loc]?)
-- 12
macro "pac_rw_disjoint_left" x₁:ident x₂:ident x₃:ident : tactic => `(tactic| (
    rw [Finset.disjoint_left]
    intro $x₁ $x₂ $x₃))
-- 13
syntax "pac_simp_mem_attach7" (" [" (Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| pac_simp_mem_attach7 $[[$xs,*]]? $[$loc]?) =>
    `(tactic| simp only [Finset.mem_attach, Finset.mem_filter, Finset.univ_eq_attach, true_and, $(xs.getD ⟨#[]⟩),*] $[$loc]?)
-- 14
macro "pac_rw_mem_filter3" x₁:ident x₂:ident x₃:ident : tactic => `(tactic| (
    rw [Finset.mem_filter, optPlays, Finset.mem_filter] at $x₁:ident
    obtain ⟨$x₂:ident, $x₃:ident⟩ := List.head?_eq_some_iff.mp $x₁:ident.2))
-- 15
syntax "pac_simp_mem_filter9" (" [" (Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| pac_simp_mem_filter9 $[[$xs,*]]? $[$loc]?) =>
    `(tactic| simp only [mem_filter, mem_univ, true_and, $(xs.getD ⟨#[]⟩),*] $[$loc]?)
-- 16
macro "pac_apply_sum_congr3" x₁:ident x₂:ident : tactic => `(tactic| (
    apply Finset.sum_congr rfl
    intro $x₁ $x₂))
-- 17
syntax "pac_rw_mem_insert" (" [" Lean.Parser.Tactic.rwRule,* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| pac_rw_mem_insert $[[$xs,*]]? $[$loc]?) =>
    `(tactic| rw [Finset.mem_insert, Finset.mem_singleton, $(xs.getD ⟨#[]⟩),*] $[$loc]?)
-- 18
macro "pac_rw3" x₁:ident x₂:ident : tactic => `(tactic| (
    rw [$x₁:ident] at $x₂:ident
    exact $x₂:ident))
-- 19
macro "pac__inl" x₁:ident : tactic => `(tactic| · exact Or.inl $x₁)
-- 20
macro "pac_rw_mem_image" x₁:ident : tactic => `(tactic| rw [Finset.mem_image] at $x₁:ident)
```

* `pac_simp_mem_insert`: `Imo1964P4.generalized`, `Imo1970P6.triple_perm`, `Imo1973P6.Q_row_neighbour_quot`, `Imo1973P6.imo1973_p6`, `Imo1974P4.imo1974_p4`, `Imo1978P1.imo1978_p1`, `Imo1986P1.imo1986_p1`, `Imo1988P2.colour_pair_eq_zero_iff` …
  * Compfiles.Imo1964P4, `Imo1964P4.generalized`: `simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb` ⇒ `pac_simp_mem_insert at ha hb`
* `pac_simp_mem_filter3`: `Imo1973P6.imo1973_p6`, `Imo1990P2.card_univ_filter_val_mod_eq`, `Imo1992P3.shrink_coloredEdges`, `Imo1992P6.msos.is_sum_of_pos_squares`, `Imo2009P6.embedFinLE_map_Iic`, `Imo2009P6.embedFinLE_map_Iio`, `Imo2009P6.imo2009_p6_aux1`, `Imo2016P2.card_filter_grid` …
  * Compfiles.Imo1973P6, `Imo1973P6.imo1973_p6`: `simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]` ⇒ `pac_simp_mem_filter3 [ne_eq]`
* `pac_by_contr_Not`: `Bulgaria1998P6.lemma_1'`, `Canada1998P5.canada1998_p5`, `Imo1970P6.hull_case`, `Imo1970P6.quad_case`, `Imo1973P3.aux_1`, `Imo1974P4.imo1974_p4`, `Imo1975P2.imo1975_p2`, `Imo1976P3.det_of` …
  * Compfiles.Bulgaria1998P6, `Bulgaria1998P6.lemma_1'`: `by_contra hle push Not at hle` ⇒ `pac_by_contr_Not hle`
* `pac_simp_mem_filter4`: `Imo1988P2.count_good`, `Imo1994P3.card_two_Ico`, `Imo1995P6.card_range_filter_eq_one`, `Imo2002P1.choiceCount_fst`, `Imo2002P1.choiceCount_snd`, `Imo2002P1.image_fst_eq`, `Imo2004P3.rect_filter_fst_card`, `Imo2004P3.rect_filter_snd_card` …
  * Compfiles.Imo1988P2, `Imo1988P2.count_good`: `simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]` ⇒ `pac_simp_mem_filter4 [Finset.mem_union, Finset.mem_Icc]`
* `pac_apply_sum_congr2`: `Imo1966P5.imo1966_p5_generalized`, `Imo1976P5.imo1976_p5`, `Imo1993P6.tot_eq`, `Imo2002P4.pairSum_lt`, `Imo2016P2.Balanced.three_dvd_card`, `Imo2016P2.balanced_of_fibers`, `Imo2016P2.card_filter_grid`, `Imo2016P2.vitalDiffCells_card` …
  * Compfiles.Imo1966P5, `Imo1966P5.imo1966_p5_generalized`: `apply Finset.sum_congr rfl intro j _` ⇒ `pac_apply_sum_congr2 j`
* `pac_`: `Imo1970P6.not_acuteSet_of_bad`, `Imo1976P6.imo1976_p6`, `Imo1986P6.exists_cycle`, `Imo1991P3.smallPrimeFactor_dvd`, `Imo1991P5.map_mean3_le_mean3_map_of_concaveOn`, `Imo1993P1.imo1993_p1`, `Imo1995P6.imo1995_p6`, `Imo2009P6.imo2009_p6_aux1` …
  * Compfiles.Imo1970P6, `Imo1970P6.not_acuteSet_of_bad`: `· exact hbad · exact hbad.swap₂₃` ⇒ `pac_ hbad hbad.swap₂₃`
* `pac_apply_sum_congr4`: `Imo1993P6.catL`, `Imo1993P6.tot_cat`, `Imo2002P4.pairSum_lt`, `Imo2018P5.S_sub`, `Usa1994P5.altSum_card`, `Usa2006P3.Fs_cast`, `Usa2006P3.Fs_two_mul`, `Usa2013P5.digitCount_mul_ten_mod` …
  * Compfiles.Imo1993P6, `Imo1993P6.tot_cat`: `apply Finset.sum_congr rfl intro i hi rw [Finset.mem_range] at hi` ⇒ `pac_apply_sum_congr4 i hi`
* `pac__update2`: `Imo2019P5.card_filter_true_eq_card_filter_false`, `Imo2019P5.two_mul_card_filter_pair`
  * Compfiles.Imo2019P5, `Imo2019P5.card_filter_true_eq_card_filter_false`: `· intro c _ calc Function.update (Function.update c i (!c i)) i (!Function.update c i (!c i) i) = Function.update (Function.update c i (!c i)) i (c` ⇒ `pac__update2 c i`
* `pac_rw_cospherical_if2`: `Imo2023P2.Imo2023q2Cfg.sphereOrder_ASFM`, `Imo2023P2.Imo2023q2Cfg.sphereOrder_BACE`, `Imo2023P2.Imo2023q2Cfg.sphereOrder_BACF`, `Imo2023P2.Imo2023q2Cfg.sphereOrder_BAME`, `Imo2023P2.Imo2023q2Cfg.sphereOrder_BASC`, `Imo2023P2.Imo2023q2Cfg.sphereOrder_BSCM`, `Imo2023P2.Imo2023q2Cfg.sphereOrder_PAFE`
  * Compfiles.Imo2023P2, `Imo2023P2.Imo2023q2Cfg.sphereOrder_BASC`: `rw [EuclideanGeometry.cospherical_iff_exists_sphere] use cfg.Ω repeat rw [Set.insert_subset_iff] rw [Set.singleton_subset_iff] constructorm* _ ∧` ⇒ `pac_rw_cospherical_if2 cfg.Ω`
* `pac_rw_mem_range`: `Imo1970P2.pow_mul_value_lt`, `Imo1990P2.card_le_of_bad`, `Imo1990P2.card_range_filter_mod_eq`, `Imo1993P6.L_eFn`, `Imo1993P6.LcState`, `Imo1996P6.imo1996_p6`, `Imo2002P1.downward_closed_iff_lt_card`, `Imo2002P4.pairSum_lt` …
  * Compfiles.Imo1970P2, `Imo1970P2.pow_mul_value_lt`: `rw [Finset.mem_range] at hi` ⇒ `pac_rw_mem_range hi`
* `pac_simp_mem_insert_iff`: `Imo1971P5.exists_three_of_infinite`, `Imo1976P3.imo1976_p3`, `Imo1977P5.aux_1`, `Imo1977P5.imo1977_p5`, `Imo1989P3.collinear_of_dist_eq`, `Imo1992P1.imo1992_p1`, `Imo1999P4.imo1999_p4`, `Imo2002P5.imo2002_p5` …
  * Compfiles.Imo1971P5, `Imo1971P5.exists_three_of_infinite`: `simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hrpq` ⇒ `pac_simp_mem_insert_iff [not_or] at hrpq`
* `pac_rw_disjoint_left`: `CIIM2022P6.ciim2022_p6`, `CIIM2022P6.sum_div_pow_le_one`, `Imo1978P3.imo1978_p3`, `Imo1985P3.o_add_X_pow_mul`, `Imo1988P2.count_good`, `Imo1990P2.bad_disjoint_translate`, `Imo1994P3.card_three_Ioc_succ`, `Imo1994P3.f_eq` …
  * Compfiles.CIIM2022P6, `CIIM2022P6.sum_div_pow_le_one`: `rw [Finset.disjoint_left] intro S hS hSimg` ⇒ `pac_rw_disjoint_left S hS hSimg`
* `pac_simp_mem_attach7`: `Imo1978P6.induction_step`, `Imo2023P4.imo2023_p4_generalized`
  * Compfiles.Imo1978P6, `Imo1978P6.induction_step`: `simp only [Finset.mem_map, Finset.mem_attach, DFunLike.coe, true_and, Subtype.exists, Finset.mem_erase, ne_eq, Finset.mem_inter, Finset.mem_filter,` ⇒ `pac_simp_mem_attach7 [Finset.mem_map, DFunLike.coe, Subtype.exists, Finset.mem_erase, ne_eq, Finset.mem_inter] at hx`
* `pac_rw_mem_filter3`: `Usa2000P3.card_optPlays_head_blue`, `Usa2000P3.card_optPlays_head_red`, `Usa2000P3.card_optPlays_head_white`
  * Compfiles.Usa2000P3, `Usa2000P3.card_optPlays_head_blue`: `rw [Finset.mem_filter, optPlays, Finset.mem_filter] at hl obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hl.2` ⇒ `pac_rw_mem_filter3 hl t rfl`
* `pac_simp_mem_filter9`: `Imo2000P3.phase2`, `Imo2017P5.aux`, `Imo2017P5.main_aux`, `Imo2019P5.card_filter_true`, `Imo2019P5.two_mul_card_filter_pair`, `Imo2020P6.exists_between_and_separated`, `Imo2025P6.DisjointSetup.pivot_nonempty`, `Imo2025P6.DisjointSetup.wx_bounds` …
  * Compfiles.Imo2000P3, `Imo2000P3.phase2`: `simp only [mem_filter, mem_univ, true_and, not_le] at hl` ⇒ `pac_simp_mem_filter9 [not_le] at hl`
* `pac_apply_sum_congr3`: `Imo1968P6.imo1968_p6`, `Imo1973P6.imo1973_p6`, `Imo1983P6.cauchy_schwarz_equals`, `Imo1986P6.balanced_of_alone_col`, `Imo1986P6.main_lemma`, `Imo2009P6.imo2009_p6_aux1`, `Imo2009P6.prefix_extendPerm`, `Imo2012P6.imo2012_p6` …
  * Compfiles.Imo1968P6, `Imo1968P6.imo1968_p6`: `apply Finset.sum_congr rfl intro k hk` ⇒ `pac_apply_sum_congr3 k hk`
* `pac_rw_mem_insert`: `Imo1966P5.imo1966_p5_generalized`, `Imo1988P2.pair_eq`, `Imo1995P6.imo1995_p6`, `Imo1995P6.shiftSet_iterate_mem_U`, `Imo2011P1.filter_subset_target`, `Imo2011P1.pairCount_eq_four`, `Imo2019P3.degree_eq_two_of_forall_mem_support`, `Imo2019P3.exists_toggle_connected` …
  * Compfiles.Imo1966P5, `Imo1966P5.imo1966_p5_generalized`: `rw [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]` ⇒ `pac_rw_mem_insert [Finset.mem_filter]`
* `pac_rw3`: `Imo1973P5.imo1973_p5`, `Imo1974P4.seven_distinct_sum_32`, `Imo1978P3.a_strictMono`, `Imo1982P1.imo1982_p1`, `Imo1990P4.PRat.prime_induction`, `Imo1992P2.imo1992_p2`, `Imo1993P3.purge`, `Imo1995P6.sum_shiftSet` …
  * Compfiles.Imo1973P5, `Imo1973P5.imo1973_p5`: `rw [hnep] at hf2 exact hf2` ⇒ `pac_rw3 hnep hf2`
* `pac__inl`: `Imo1976P3.exists_packing`, `Imo1988P2.colour_pair_eq_zero_iff`, `Imo1990P5.awins_ge`, `Imo1999P2.imo1999_p2`, `Imo2007P3.imo2007_p3`, `Imo2009P6.imo2009_p6_aux1`, `Imo2011P4.balance_ne_zero`, `Imo2014P6.GP.eq_of_val_eq_zero` …
  * Compfiles.Imo1976P3, `Imo1976P3.exists_packing`: `· exact Or.inl h` ⇒ `pac__inl h`
* `pac_rw_mem_image`: `CIIM2022P6.sum_div_pow_le_one`, `Imo1974P4.imo1974_p4`, `Imo1978P3.imo1978_p3`, `Imo1986P6.balanced_image_swap`, `Imo1986P6.balanced_of_alone_row`, `Imo1990P2.bad_disjoint_translate`, `Imo1990P2.card_le_of_bad`, `Imo2002P1.choiceCount_fst` …
  * Compfiles.CIIM2022P6, `CIIM2022P6.sum_div_pow_le_one`: `rw [Finset.mem_image] at hSimg` ⇒ `pac_rw_mem_image hSimg`

Compile loop: round 1: 311 macros, 527 files compiled, 22 rewritten proofs failed; round 2: 304 macros, 24 files compiled, 0 rewritten proofs failed. Reverted in all: 22.

- round 1, `Imo1970P2.pow_cross_lt`, pac_have_mpr: `(lean.unknownIdentifier): Unknown identifier ˋ«ℝ»ˋ`
- round 1, `Imo2000P3.not_allRightOf_of_lt`, pac_have_Nonempty, pac_have_lt_of_lt_of_le: `(lean.unknownIdentifier): Unknown identifier ˋ«ℝ»ˋ`
- round 1, `Imo2000P3.strat_step`, pac_have_Nonempty, pac_have_lt_of_lt_of_le, pac_rw: `(lean.unknownIdentifier): Unknown identifier ˋ«ℝ»ˋ`
- round 1, `Imo2000P3.phase1`, pac_have_lt_of_lt_of_le: `(lean.unknownIdentifier): Unknown identifier ˋ«ℝ»ˋ`
- round 1, `Imo2000P3.allRightOf_of_ge`, pac_have_Nonempty, pac_have_lt_of_lt_of_le: `(lean.unknownIdentifier): Unknown identifier ˋ«ℝ»ˋ`
- round 1, `Imo2000P3.imo2000_p3`, pac_have_lt_of_lt_of_le: `(lean.unknownIdentifier): Unknown identifier ˋ«ℝ»ˋ`
- round 1, `Imo2012P2.aux₂`, pac_have_cast_pos: `(lean.unknownIdentifier): Unknown identifier ˋ«ℝ»ˋ`
- round 1, `Imo2012P2.aux₃`, pac_have_cast_pos: `(lean.unknownIdentifier): Unknown identifier ˋ«ℝ»ˋ`
- round 1, `Imo2012P2.aux₄`, pac_have_cast_pos: `(lean.unknownIdentifier): Unknown identifier ˋ«ℝ»ˋ`
- round 1, `Imo2012P2.aux₅`, pac_have_cast_pos: `(lean.unknownIdentifier): Unknown identifier ˋ«ℝ»ˋ`

### Top 20: Euclid–Euler (original)

| # | abstraction | kept? | uses | proofs | files | saved (gross) | declaration | net |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| 1 | `pac_rw_sigma_one_appl` | yes | 2 | 2 | 1 | 220 | 187 | 33 |
| 2 | `have t : IsMultiplicative (σ 1) := isMultiplicative_sigma simp only [IsMultiplicative, sig` | no: saves less than its declaration costs | 2 | 2 | 1 | 172 | 184 | -12 |
| 3 | `rw [sigma_one_apply_prime_pow (prime_two), Nat.geomSum_eq] · simp only [Nat.add_one_sub_on` | no: its uses overlap a kept abstraction, or failed to compile | 2 | 2 | 1 | 166 | 162 | 4 |
| 4 | `· simp only [Nat.add_one_sub_one, Nat.div_one] · simp only [Std.le_refl]` | no: saves less than its declaration costs | 2 | 2 | 1 | 104 | 127 | -23 |
| 5 | `rw [sigma_one_apply_prime_pow (prime_two), Nat.geomSum_eq]` | no: saves less than its declaration costs | 2 | 2 | 1 | 72 | 112 | -40 |
| 6 | `have t : IsMultiplicative (σ 1) := isMultiplicative_sigma` | no: saves less than its declaration costs | 2 | 2 | 1 | 62 | 124 | -62 |
| 7 | `simp only [IsMultiplicative, sigma_one, true_and] at t` | no: saves less than its declaration costs | 2 | 2 | 1 | 56 | 121 | -65 |
| 8 | `· simp only [Nat.add_one_sub_one, Nat.div_one]` | no: saves less than its declaration costs | 2 | 2 | 1 | 52 | 98 | -46 |
| 9 | `simp only [Nat.add_one_sub_one, Nat.div_one]` | no: saves less than its declaration costs | 2 | 2 | 1 | 40 | 100 | -60 |
| 10 | `· simp only [Std.le_refl]` | no: saves less than its declaration costs | 2 | 2 | 1 | 24 | 70 | -46 |
| 11 | `simp only [Std.le_refl]` | no: saves less than its declaration costs | 2 | 2 | 1 | 12 | 72 | -60 |

```lean
-- 1
macro "pac_rw_sigma_one_appl" : tactic => `(tactic| (
    rw [sigma_one_apply_prime_pow (prime_two), Nat.geomSum_eq]
    · simp only [Nat.add_one_sub_one, Nat.div_one]
    · simp only [Std.le_refl]))
-- 2 (not kept)
macro "pac_have_IsMultiplicati4" x₁:ident : tactic => `(tactic| (
    have $x₁ : IsMultiplicative (σ 1) := isMultiplicative_sigma
    simp only [IsMultiplicative, sigma_one, true_and] at $x₁))
-- 3 (not kept)
macro "pac_rw_sigma_one_appl2" : tactic => `(tactic| (
    rw [sigma_one_apply_prime_pow (prime_two), Nat.geomSum_eq]
    · simp only [Nat.add_one_sub_one, Nat.div_one]))
-- 4 (not kept)
macro "pac__add_one_sub_on4" : tactic => `(tactic| (
    · simp only [Nat.add_one_sub_one, Nat.div_one]
    · simp only [Std.le_refl]))
-- 5 (not kept)
macro "pac_rw_sigma_one_appl5" : tactic => `(tactic| rw [sigma_one_apply_prime_pow (prime_two), Nat.geomSum_eq])
-- 6 (not kept)
macro "pac_have_IsMultiplicati3" x₁:ident : tactic => `(tactic| have $x₁ : IsMultiplicative (σ 1) := isMultiplicative_sigma)
-- 7 (not kept)
macro "pac_simp_IsMultiplicati5" x₁:ident : tactic => `(tactic| simp only [IsMultiplicative, sigma_one, true_and] at $x₁)
-- 8 (not kept)
macro "pac__add_one_sub_on3" : tactic => `(tactic| · simp only [Nat.add_one_sub_one, Nat.div_one])
-- 9 (not kept)
macro "pac_simp_add_one_sub_on3" : tactic => `(tactic| simp only [Nat.add_one_sub_one, Nat.div_one])
-- 10 (not kept)
macro "pac__le_refl2" : tactic => `(tactic| · simp only [Std.le_refl])
-- 11 (not kept)
macro "pac_simp_le_refl2" : tactic => `(tactic| simp only [Std.le_refl])
```

* `pac_rw_sigma_one_appl`: `Euclid`, `Euler`
  * CaseStudies.EuclidEuler.Original, `Euclid`: `rw [sigma_one_apply_prime_pow (prime_two), Nat.geomSum_eq] · simp only [Nat.add_one_sub_one, Nat.div_one] · simp only [Std.le_refl]` ⇒ `pac_rw_sigma_one_appl`

Compile loop: round 1: 1 macros, 1 files compiled, 0 rewritten proofs failed. Reverted in all: 0.

## 7. Verdict on the top 10: mathematics, proof technique, or plumbing?

An honest reading of the top 10 kept macros of each corpus with 500 or more proved theorems.
"Plumbing" means unfolding definitions, normalizing membership or coercions, side conditions, or
goal management. "Local" means one file.

**Analysis I**

| # | macro | what it does | verdict |
|---:|---|---|---|
| 1 | `pac_simp_a` | `simp only [BoundedInterval.a, BoundedInterval.b]`: unfold the endpoints of the custom interval structure | plumbing |
| 2 | `pac_simp_smul_apply3` | evaluate a finite sum and a scalar multiple of functions pointwise | plumbing (3 files) |
| 3 | `pac_congr_iff_false` | rewrite a vertex set through one fixed equivalence (`VEquiv`), in 4 sibling degree lemmas | plumbing, local copy-paste |
| 4 | `pac_simp_toSet` | two points of a bounded interval differ by at most its length (`abs_sub_le_iff`) | **mathematics**, small and local (2 proofs); lemma-shaped |
| 5 | `pac_apply_tsum_nonneg` | the series of box volumes is nonnegative | plumbing (side condition) |
| 6 | `pac_rw_card_neighborF` | count a degree as the card of the neighbour set, transported through an equivalence and split over a sum type | **proof technique**, local to the same 4 degree lemmas |
| 7 | `pac_simp_mem_image` | `simp only [Finset.mem_image, Finset.mem_univ, true_and]` | plumbing (3 files) |
| 8 | `pac_calc_card2` | a cardinality computation copied between the same degree lemmas | plumbing, local copy-paste |
| 9 | `pac_rw_sum_add_tsum_n` | split a series into its first `k+1` terms and the tail, then peel off the last term | **proof technique**, local (2 proofs) |
| 10 | `pac_simp_zpow_neg` | normalize `2 ^ (-n)` side lengths of dyadic cubes | plumbing |

**3 of 10** (#4, #6, #9), each in one file. The macros used across files (#2, #7, and further
down `pac_by_contr_Not`, `pac_apply_sum_congr`, `pac_congr`) are all plumbing.

**Archive + Counterexamples**

| # | macro | what it does | verdict |
|---:|---|---|---|
| 1 | `pac_simp_reflect` | unfold `MonsterData.reflect` and `Fin.rev` (IMO 2024 Q5) | plumbing, local |
| 2 | `pac_revert_imp_false` | revert, then unfold `1 < card (filter …)` | plumbing, local |
| 3 | `pac__monsterCells` | membership in the monster cells by unfolding, then `lia` | plumbing, local |
| 4 | `pac_simp_mk_one` | `Fin` arithmetic about row 1 | plumbing, local |
| 5 | `pac_simp_cyclotomic_pri27` | expand `Φ_p` for a prime `p` as `1 + X + … + X^(p-1)` | plumbing (computation with an existing lemma), local |
| 6 | `pac_simp_play` | unfold the game's `play` function | plumbing, local |
| 7 | `pac_have_theta` | `θ² = 0` gives `θⁿ = 0` for `n ≥ 2`, so sums truncate | **mathematics**, local (Grothendieck power) |
| 8 | `pac_simp_mem_filter` | `simp only [Finset.mem_filter, Finset.mem_range]` | plumbing |
| 9 | `pac_rw_theClosedSix7` | unfold Kuratowski's fourteen sets | plumbing, local |
| 10 | `pac_rw_aA` | `algebraMap a = a • 1` | plumbing, local |

**1 of 10.**

**compfiles**

| # | macro | what it does | verdict |
|---:|---|---|---|
| 1 | `pac_simp_mem_insert` | `simp only [Finset.mem_insert, Finset.mem_singleton, …]`: membership in an explicit finite set (36 files) | plumbing |
| 2 | `pac_simp_mem_filter3` | `simp only [Finset.mem_filter, Finset.mem_univ, true_and, …]` (30 files) | plumbing |
| 3 | `pac_by_contr_Not` | `by_contra h; push Not at h`: proof by contradiction with the negation pushed in (91 files) | **proof technique**, though Mathlib already has it as `by_contra!` |
| 4 | `pac_simp_mem_filter4` | `simp only [Finset.mem_filter, Finset.mem_range, …]` (20 files) | plumbing |
| 5 | `pac_apply_sum_congr2` | `apply Finset.sum_congr rfl; intro x _`: compare two sums term by term (33 files) | plumbing (a congruence step) |
| 6 | `pac_` | `· exact a` `· exact b`: close two goals (30 files) | plumbing |
| 7 | `pac_apply_sum_congr4` | #5, then `rw [Finset.mem_range]` on the index hypothesis (10 files) | plumbing |
| 8 | `pac__update2` | flipping a Boolean twice at one point gives back the function (`Function.update`) | **mathematics**, trivial and local (2 proofs) |
| 9 | `pac_rw_cospherical_if2` | show points are concyclic by exhibiting the circle, then split the membership goals | **proof technique**, local (IMO 2023 P2) |
| 10 | `pac_rw_mem_range` | `rw [Finset.mem_range] at h` (31 files) | plumbing |

**3 of 10** (#3, #8, #9), and #3 already exists as a Mathlib tactic. Beyond the top 10, the
cross-file macros are the same kind: `rw [h] at h'; exact h'` (44 files), `rw [Finset.disjoint_left]
; intro …` (32 files), `· exact Or.inl h` (28 files).

**Summary.** The structure that recurs in less curated Lean is mostly **idiom and plumbing**:
`Finset` membership simp sets, unfolding a project's own definitions, sum congruence, closing
goals. In a corpus written by many people (compfiles) it recurs **across** files, which it never
did in Mathlib. That is the one qualitative difference the corpus makes. The mathematics that
recurs, such as a series split, a degree count through an equivalence, or the concyclicity of a
configuration, recurs only between siblings in one file, exactly as in Mathlib.

## 8. Verdict against the bar

| | result |
|---|---|
| gate | **met**: all kept macros and 4,734 rewrites in 375 files compile (plus 2 in Euclid–Euler), and CI re-checks them |
| pass: a corpus with ≥ 500 proved theorems, net ≥ 3%, ≥ 5 kept in ≥ 2 files, ≥ 5 of the top 10 real | **no**: no corpus reaches 3% (best 1.42%) or 5 of 10 (best 3) |
| fail: every corpus under 1% | **no**: *Analysis I* is at 1.42% (compfiles 0.98%, Archive 0.15%) |
| **verdict** | **INCONCLUSIVE** |

The inconclusive verdict rests on one corpus, 0.42 points above the 1% line, and most of that
saving comes from two files. Without `MeasureTheory.Section_1_2_1` and `Misc.erdos_613`,
*Analysis I* would save 0.59%, even keeping every macro that still pays for itself on the rest,
and would be under 1% too.
So the evidence leans toward "method", but the bar was fixed before the run and its verdict is
INCONCLUSIVE.

## 9. Recommendation

1. **Treat "method" as the practical answer, and stop tactic-text compression as the road to
   M2.** Across about 9,000 proved theorems and 4.9 million characters of less curated proof
   text, the corpus changes the saving by a factor of 0.4 to 3.5 against Mathlib, never by an
   order of magnitude. The optimistic bounds for compfiles (−3.66%) and *Analysis I* (−4.56%)
   are both above 3%. They don't count, because they assume 3-character names and skip the
   compile check, and what they add is still plumbing. So a fourth corpus could at best turn
   criterion (1) into a narrow pass and would still fail criterion (3).
2. **Do not run more corpora for this question.** The one candidate that might still move it is a
   corpus where many people prove the *same* statements: student solutions to the *Analysis I*
   exercises, which live in forks of `teorth/analysis`. Even there, the recurring structure is
   likely to be the same idioms.
3. **If paclib continues, change what it optimizes.** What recurs everywhere is plumbing that
   automation already absorbs: `Finset` membership sets are what `simp` and `grind` do, and
   `by_contra h; push Not at h` is `by_contra!`. Long competition proofs (compfiles, median 219
   characters, 6 times Mathlib's) have room to shrink, but through **re-proving with existing
   automation** (M2 scoped as G3, as M1c suggested), not through a learned library. compfiles is
   the natural corpus for that experiment, with the M1c size metric.

## 10. Limitations

* **Judgments are one reader's.** The verdicts in §7 are mine (Claude's), made with the macro
  text and its uses. A second reader might count #2 or #5 of compfiles (pointwise evaluation, sum
  congruence) as technique; that would not reach 5 of 10 in any corpus.
* **Archive + Counterexamples is not uncurated.** It is reviewed as part of Mathlib, and its
  result (−0.15%) is Mathlib-like. Only *Analysis I* and compfiles are really less curated.
* **Analysis I is mostly not the book.** With 62% of the written theorems excluded as exercises,
  the remaining corpus is dominated by `MeasureTheory` (72% of the proof text), written by few
  authors.
* **Same method limits as M1c**: whole-tactic windows only, identifier parameters only (term holes
  would need parenthesization), no nesting of macros, greedy selection, the 2-proof minimum and
  the MDL rule. Readable `pac_…` names cost characters; the bound shows the effect of 3-character
  names.
* **Options.** *Analysis I* is compiled without its `doc.verso` option, which only affects
  docstrings. All 106 files compile without errors under the default options.
* **compfiles** is pinned at the last commit for Lean v4.36.0 (2026-12-05), one week behind its
  latest commit.
* **Euclid–Euler** has 8 theorems; its numbers (−0.64%, bound −2.66%, no statement families)
  describe one person's style but decide nothing.
