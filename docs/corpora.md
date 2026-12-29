# AI-written Lean repositories for paclib

The owner asked on 2026-12-26 for a list of repositories for paclib to work through, starting from definitions and
basic lemmas and leaving the main results for later. This is the list, with the order we suggest. Everything was
counted on 2026-12-26 from the commits below (fermats-last-theorem and
ten-proofs on 2026-12-27, Stacks and CFSG on 2026-12-29, gln on 2026-12-30). Nothing was built for this page, and no proof was checked.

## 1. The suggested order

Three things decide it: how much of the repository is definitions that many files share, whether it is on
paclib's Lean and Mathlib (4.36.0, `fc4f59e5`), and whether we can build it.

| | Repository, part | Why here | Lines | Definitions | Lean | Where to build |
|---|---|---|---|---|---|---|
| 1 | crypto-notes, `lean/shared`, `common` and `block-ciphers` of note 000017 | One library of machines, circuits, probability and cryptography that 206 of the other 221 notes with Lean code import | 192k | 3,859 | 4.34.1 | cloud, about 45 min |
| 2 | CSLib, tag `v4.36.0` | Small, on paclib's version, and the base that cslib-frontier builds on | 54k | 1,573 | 4.36.0 | cloud, about 15 min |
| 3 | formal-conjectures, `FormalConjecturesForMathlib`, then the proved statements | Small, on paclib's version, and everything in that folder has a proof | 28k | 814 | 4.36.0 | cloud, about 10 min |
| 4 | Tau Ceti, tag `v4.36.0` | A general library of basic mathematics, on paclib's version; go folder by folder | 7.6M | 59,389 | 4.36.0 | small folders in the cloud, the rest on the test machine |
| 5 | abc-lean, `src/Definitions` and `src/Lib` | Background theory kept apart from the new argument, on paclib's version | 320k | 3,144 | 4.36.0 | cloud, 1 to 2 hours |
| 6 | riemann-hypothesis (Lean community), `src/Lib` | The same split; background analysis and number theory | 286k | 3,286 | 4.38.0-rc2 | test machine: 380 of its 497 files import Tau Ceti. The older grh-lean needs only Mathlib and would build in the cloud |
| 7 | cslib-frontier, `Computability` first | The largest set of machine, circuit and complexity definitions | 3.0M | 52,344 | 4.37.0 | test machine |
| 8 | formal-math, the parts not read yet | `eth` and `vp-vnp` are done (A5); `lattices` is most of the rest | 1.3M | 34,739 | 4.33.1, 4.34.1 | cloud, project by project |
| 9 | fermats-last-theorem, `Definitions` | Number theory and algebraic geometry, with the definitions in a folder of their own; names are machine-made and most comments were removed | 279k | 9,490 | 4.33.1 | cloud, but Mathlib must be compiled first |
| 10 | ten-proofs, in the version that lean-pool keeps | Ten results of OpenAI; the definitions are mixed in with the proofs | 550k | 9,423 | 4.32.0 (4.35.0-rc3 in lean-pool) | cloud, one result at a time |
| 11 | openai/math, family by family | Two families done (A5); very large, so take the definitions of one subject at a time | 41.5M | 1,684,645 | 4.34.1 | cloud for one family, test machine for more |
| 12 | PaperLib (main repository of formal-papers) | Broad and made for reuse, but its own README calls it less curated than Tau Ceti | 39M | 302,287 | 4.37.0 | test machine |
| 13 | Stacks, `StacksCore` | Commutative algebra, topology and category theory, reviewed by people and written to Mathlib's standards | 37k | 538 | 4.37.0 | not built; lemmas are adapted one by one |
| 14 | CFSG, folders `GroupTheory`, `LinearAlgebra`, `Combinatorics` and `GroupActions` | Finite groups; start with the files that need little else | 346k | 1,813 | 4.37.0 | small pieces in the cloud; a full build takes about a day |
| 15 | gln, `ForMathlib` | Number theory, valuations and linear algebra in a folder that is named after Mathlib and imports nothing else of the repository. Read the note in §2 first | 105k | 1,355 | 4.34.1 | not built; lemmas are adapted one by one |

Row 7 is counted at tag `v4.37.0`. The definitions of rows 8, 11 and 12 are those of the whole repository. Row 10 is counted in
ten-proofs itself. Rows 13 and 14 were added on 2026-12-29 and row 15 on 2026-12-30. They have the last numbers so that the others keep theirs. Rows 13 to 15 do not wait for the rows
above it.

The first five rows and rows 13 to 15 have been started: [crypto-notes.md](crypto-notes.md) has the results of the first batch of row 1,
[cslib-formal-conjectures.md](cslib-formal-conjectures.md) those of rows 2 and 3, and [tau-ceti-abc-lean.md](tau-ceti-abc-lean.md) those of
rows 4 and 5, [stacks.md](stacks.md) those of row 13, [cfsg.md](cfsg.md) those of row 14, and
[gln.md](gln.md) those of row 15.

The first two fit the question of the two models of computation (A5 §8):

* Note 000017 has one `Circuit` "for every choice of gates": a gate is any Boolean function, and a predicate on
  gates says which ones are allowed. That is a generalization of the kind the owner describes, already written.
* It also proves that its polynomial time is the same as that of Mathlib's Turing machines (`polyTime_iff_tm2`). Anthropic's
  ETH proof uses Mathlib's machines, so the two can be linked.
* CSLib has a third model, the multitape machine `MultiTapeTM`, which cslib-frontier builds on.

**Build times are estimates.** A5 built 73k and 152k lines in 17 and 33 minutes on the cloud's four cores,
about 4,500 lines a minute, with Mathlib from the cache. Single files can need far more memory than the average:
one in openai/math needed more than 12 GB (A5 §6), and the cloud machine has 15 GB in all. The test machine
(i5-10400, 6 cores, 32 GB) has room for those. At this rate Tau Ceti from source is about 28 hours on four cores
and PaperLib about 6 days, so both should come from their own caches. The Tau Ceti cache hosts
(`cache.taucetiproject.org`, `trusted-cache.taucetiproject.org`) are not among the hosts this cloud environment may
reach. PaperLib's cache is on `storage.googleapis.com`, which it may, but PaperLib needs Tau Ceti too.
Neither cache has been tried.

## 2. All the sources

### The ones the owner named

| Repository | Commit | Licence | Files | Lines | Theorems | Definitions | Lean, Mathlib |
|---|---|---|---|---|---|---|---|
| [anthropics/formal-math](https://github.com/anthropics/formal-math) | `6bb031d` | Apache 2.0 | 6,480 | 1.3M | 86,170 | 34,739 | 4.33.0-rc2 to 4.34.1, by project |
| [openai/math](https://github.com/openai/math) | `25d68c0` | Apache 2.0 | 235,903 | 41.5M | 3,179,097 | 1,684,645 | 4.34.1, `d13f23b7` |
| [anthropics/crypto-notes](https://github.com/anthropics/crypto-notes) | `a9d52cd` | MIT or CC0 | 139,383 | 20.6M | 1,277,233 | 761,265 | 4.34.1, `d13f23b7` |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) (PaperLib) | `a83cc06` | Apache 2.0 | 43,617 | 39.1M | 2,005,975 | 302,287 | 4.37.0, `b19a33db` |
| [anthropics/fermats-last-theorem](https://github.com/anthropics/fermats-last-theorem) | `6e837e7` | Apache 2.0 | 60,478 | 13.5M | 611,659 | 102,936 | 4.33.1, `db584cd6` |
| [openai/ten-proofs](https://github.com/openai/ten-proofs) | `94bc0fe` | Apache 2.0 | 23 | 550k | 18,261 | 9,423 | 4.32.0, `81a5d257` |
| [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | `d3dbc6f` | Apache 2.0 | 2,841 | 302k | 13,608 | 5,711 | 4.36.0, `fc4f59e5` |
| [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks) | `d759079` | Apache 2.0 | 64,216 | 18.5M | 536,516 | 194,929 | 4.37.0, `b19a33db` |
| [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG) | `a41915e` | Apache 2.0 | 228,491 | 42.7M | 1,707,751 | 444,988 | 4.37.0, `b19a33db` |
| [constantterm/gln](https://github.com/constantterm/gln) | `9924a35` | Apache 2.0 | 129,497 | 18.2M | 1,199,529 | 344,951 | 4.34.1, `d13f23b7` |
| the 43 `formal-papers-PERIOD` repositories | 2026-12-26 | Apache 2.0 | 215,132 | 190.3M | 8,485,371 | 1,851,091 | 4.36.0, `fc4f59e5` |
| Alpöge's Riemann hypothesis release, [copy](https://github.com/tamnd/riemann-lean) | `54f24d4` | **none** | 175,187 | 17.4M | 818,755 | 234,471 | 4.33.1, `0df444a3` |

* **crypto-notes**: two thirds of the lines (13.7M) are note 000001, a threshold signature implementation verified in Lean.
  The notes that share note 000017's library are the ones that suit paclib.
* **openai/math**: one library, and definitions are shared by importing. Many definitions are tables of data: one short
  definition of a map `Fin 3 → Fin 2` occurs 45,147 times under different names. Filter these out first.
* **fermats-last-theorem** (added on 2026-12-27): a proof along the route of Frey, Serre, Ribet, Wiles and Taylor–Wiles. `Definitions/` has
  the definitions with their basic lemmas (19,176 theorems), `Theorems/` one statement a file (29,511), and `P2M/` the proofs. Of the 1,450 files in
  `Definitions/`, 1,279 (240k lines) need nothing but Mathlib and each other. The other 171 use theorems of the
  proof, so they can wait. 106 files contain material from the Imperial College FLT project and flt-regular, also Apache 2.0, and
  `ATTRIBUTION.md` names their authors: a lemma taken from one of those files must keep that credit.
  Its README says that no ready-made Mathlib fits its versions. Compiling Mathlib took its authors 13 minutes with 96 jobs, so about five
  hours on four cores. Some modules of the full proof need up to 36 GB, more than the test machine has.
* **ten-proofs** (added on 2026-12-27): OpenAI's ten results of the summer, in ten files of 3k to 130k lines. It is not part of openai/math: the
  two share 11 definition texts. lean-pool has a copy of it, on a newer Lean and mostly split into smaller files
  (the 130k-line `GapCVP.lean` is 70 files there), with 7,058 of the 8,651 definition texts unchanged. Use that copy,
  and do not count the two as separate sources: a lemma found in both is one lemma.
* **formal-conjectures** (added on 2026-12-27): mostly statements, and the owner asked to use only what is proved. By
  the source text (no `sorry` in the declaration), that is:
  * all of `FormalConjecturesForMathlib/` (290 files, 1,109 theorems, 814 definitions): background that Mathlib lacks. The
    repository does not allow `sorry` there. This is the part to start with.
  * in `FormalConjectures/`: 232 statements tagged as solved research problems, 214 textbook facts, 1,420 helper lemmas without a tag, and
    4,037 tests of the definitions. Three of the 232 use `native_decide`. Check the others with `#print axioms`, because a
    proof can still call a lemma that has none.
  * left out: 2,559 open problems and 3,764 solved ones that end in `sorry`. For about 2,250 of the solved ones the
    repository links a Lean proof kept somewhere else, 422 of them in [plby/lean-proofs](https://github.com/plby/lean-proofs).
  * the Lean code is Apache 2.0, but the repository says that text taken from Wikipedia, MathOverflow and the OEIS keeps its own
    licence (CC BY-SA), so do not copy the comments.
* **formal-papers**: 24,834 papers, each its own package on top of PaperLib. The papers hold main results, so they are
  not in the order above. PaperLib states about 180 deep theorems as axioms ("megatheorems") at this commit, and tags about
  1,200 more results that depend on them. A lemma taken from PaperLib must be checked with `#print axioms`.
  Its tag `v4.36.0` is on paclib's version but twice the size (81M lines), because unused modules were removed on 2026-12-08.

* **Stacks** (added on 2026-12-29): a formalization of the Stacks project. `StacksCore/` (441 files, 1,870 theorems) was reviewed by people. `StacksFrontier/` is all
  the rest: AI agents wrote it, and it has not been through that review, so read a statement from it with more care. The README says that there is no `sorry`, and we found none.
  The text of the Stacks project is under the GNU Free Documentation License, so do not copy it into docstrings.
* **CFSG** (added on 2026-12-29): the classification of finite simple groups, on top of Mathlib and Tau Ceti. Its README says that the proof has no `sorry` and uses only the three
  standard axioms. The one `sorry` we found is in `Comparator/Challenge.lean`, which only states the theorem.
  * Most of it is one long proof. The folders of row 14 are 1,901 files, and 459 of them (54k lines) need only Mathlib, each other, and the small
    folders `Algebra` and `Foundations`. Start with those.
  * `CFSG/ThirdParty/` (1.3M lines) has code from Qiuzhen-CFSG, BrauerInduction, odd-order, Tau Ceti and Mathlib, all Apache 2.0. A lemma taken from there must
    keep that credit, and its Tau Ceti part is not a separate source.
* **gln** (added on 2026-12-30): the Langlands correspondence for `GL_n` over number fields. The README also lists Ramanujan, Selberg, the grand Riemann hypothesis and Fontaine–Mazur for
  abelian varieties. These would be some of the greatest theorems of our time, the author is anonymous, and we have checked none of the proofs.
  * All 516 `sorry` are in `Challenge.lean`, which only states the results. In the rest a search finds no `sorry`, no `axiom` and no `native_decide`. That says little until Lean has built it and
    `#print axioms` has been run, and whether the statements mean what their names say is a question of its own.
  * For paclib this matters less, since every lemma that goes in is proved again here. `ForMathlib/` (767 files, 9,402 theorems) has the general lemmas: 194 files on number theory, 47 on linear algebra, 47 on
    analysis, 37 on number fields and 33 on valuations. They import only Mathlib and each other. The other folders are parts of the long proof.
  * It has the same Lean and Mathlib as crypto-notes, so the tools built for that one read it too. Don't build all of it on the test machine.
  * 2,971 of the names in `ForMathlib` are also in abc-lean, which gln does not mention. A lemma from those folders has to be looked up in abc-lean first ([gln.md](gln.md), §2).

### Alpöge's Riemann hypothesis and the other results

The zip files are not needed: everything is on GitHub now, and rewrites with a licence replace the originals.

| Repository | What it is | Commit | Licence | Lines | Lean, Mathlib |
|---|---|---|---|---|---|
| [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) | The Lean community's clean-up of the short proof; the version to use | `cd18123` | Apache 2.0 | 480k | 4.38.0-rc2, `3b556f81` |
| [lsernau/grh-lean](https://github.com/lsernau/grh-lean) | The short proof of RH and GRH it started from, in a readable and a compact edition | `72fead1` | Apache 2.0 | 477k and 113k | 4.35.0, `56a00585` |
| [lsernau/abc-lean](https://github.com/lsernau/abc-lean) | The other results: abc, Vojta, Mordell, Szpiro, Artin and more, rewritten in one tree | `6b1a33c` | Apache 2.0 | 559k | 4.36.0, `fc4f59e5` |
| [AndrewVSutherland/alpoge-anon-claude](https://github.com/AndrewVSutherland/alpoge-anon-claude) | Those results as released, with the coded names replaced by machine-made ones | `d4095ec` | Apache 2.0 | 14.6M | 4.34.1, `d13f23b7` |

The original RH release has no licence, no comments and 17.4M lines. One group reports a full build in 16 hours on 32
threads ([riemann-lean-account](https://github.com/vincitamore/riemann-lean-account)), which would be days on the test
machine. Sutherland's README says that abc-lean supersedes his edition as a place to work from. We suggest leaving both large ones out.

### Others we found

| Repository | What it is | Commit | Licence | Lines | Lean, Mathlib |
|---|---|---|---|---|---|
| [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) | A general library written only by AI models, on roadmaps set by people; from the Lean FRO and the Mathlib Initiative | `d91980b` (`v4.36.0`) | Apache 2.0 | 7.6M (22.5M on 2026-12-26) | 4.36.0, `fc4f59e5` |
| [cslib-community/cslib-frontier](https://github.com/cslib-community/cslib-frontier) | Computer science on top of CSLib, by people and AI agents | `f0eaf35` (`v4.37.0`) | Apache 2.0 | 9.4M | 4.37.0, `b19a33db` |
| [leanprover/cslib](https://github.com/leanprover/cslib) | The computer science library below it; listed because the others build on it; we did not check how much of it AI wrote | `22b3963` (`v4.36.0`) | Apache 2.0 | 54k | 4.36.0, `fc4f59e5` |
| [Vilin97/lean-pool](https://github.com/Vilin97/lean-pool) | 289 projects by people and by AI, brought to one Mathlib version | `01db1d7` | Apache 2.0 | 9.9M | 4.35.0-rc3, `c55e6e78` |
| [math-inc/Sphere-Packing-Lean](https://github.com/math-inc/Sphere-Packing-Lean) | Sphere packing in dimensions 8 and 24 | `1e98fb4` | Apache 2.0 | 181k | 4.28.0, `8f9d9cff` |
| [math-inc/strongpnt](https://github.com/math-inc/strongpnt) | The strong prime number theorem | `2f5835c` | **none** | 28k | 4.21.0, `308445d7` |
| [AxiomMath/erh-totally-real](https://github.com/AxiomMath/erh-totally-real) | An extension of the RH proof; rests on 3 axioms | `c578e9b` | Apache 2.0 | 1.3M | 4.36.0, `fc4f59e5` |
| [elliotglazer/ternary-goldbach](https://github.com/elliotglazer/ternary-goldbach) | Ternary Goldbach, from the RH proof | `bfc85f9` | Apache 2.0 | 219k | 4.36.0, `fc4f59e5` |
| [pmaronow/llm-audit-lean](https://github.com/pmaronow/llm-audit-lean) | One statistician's papers, checked by AI | `46b3e3f` | Apache 2.0 | 858k | 4.34.1, `d13f23b7` |

**Licences.** Everything in the order above may be reused: Apache 2.0 for all but crypto-notes, which is MIT or CC0. Apache
2.0 asks us to keep copyright notices and to say what we changed. Only the original RH release and strongpnt have no licence:
read them, but do not copy from them.

## 3. How definitions are shared

**Inside a repository, by import.** The libraries (Tau Ceti, PaperLib, cslib-frontier, note 000017) are written so that
later files import earlier definitions. Exact copies are rare there: of Tau Ceti's 59,389 definitions, 342 have the same text as another.

**Between repositories, almost not at all.** We compared the text of every definition of at least 40 characters, with its name removed,
across ten repositories (fermats-last-theorem, ten-proofs and
formal-conjectures came later and are not among them):

* 2,585 texts occur in two or more, and only 62 in three or more, out of about 2.4 million.
* Most of the 2,585 were copied on purpose. cslib-frontier shares 1,219 with openai/math and 664 with formal-math, and
  its `NOTICE` file says that it adapted code from both.
* What three or more share is tiny: `if b then 1 else -1`, `EuclideanSpace ℝ (Fin n)`, a unary code for numbers.
* The same names come back with different contents. `Circuit` is defined in seven of the ten repositories, 103 times in all,
  `Computes` in eight (213 times), and `Formula` in six (138 times).

So matching texts will not join these repositories. Definitions have to be compared after their constants have been
turned into variables, which is the generalization step. This count sees only the text: two definitions that mean the same but are
written differently count as different, and so do copies whose variables were renamed.

## 4. How it was counted

`scripts/corpora/measure.py` reads a clone without building it. It finds declarations with a regular expression, so the numbers are close
but not exact; `theorem` and `lemma` count as theorems, and `def`, `abbrev`, `structure`, `class` and `inductive`
as definitions. `scripts/corpora/overlap.py` makes the comparison of §3.

```sh
git clone --depth 1 --no-checkout https://github.com/anthropics/crypto-notes /tmp/crypto-notes
python3 scripts/corpora/measure.py /tmp/crypto-notes --defs /tmp/crypto.pkl
python3 scripts/corpora/measure.py /tmp/crypto-notes notes/000017-index-of-encryption-and-complexity-notes/lean/shared
python3 scripts/corpora/overlap.py --name Circuit crypto=/tmp/crypto.pkl openai=/tmp/openai.pkl
```

The ten repositories of §3: Tau Ceti and CSLib at `v4.36.0`, cslib-frontier at `v4.37.0`, and PaperLib, openai/math (`lean/OAI`),
crypto-notes, formal-math, abc-lean, riemann-hypothesis and lean-pool at the commits above.
