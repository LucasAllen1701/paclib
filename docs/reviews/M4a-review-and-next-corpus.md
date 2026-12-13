# Review of M4a, and which less curated corpus to try next

*Independent check of PR #8 (merged into `main` at 25e75ac), `docs/M4a.md`, the scripts in `scripts/m4a/` and the pass/fail bar in `SPEC.md` §8. No code was changed.*

## 1. Bottom line

* **M4a is a clean, honest FAIL, and the numbers hold up.**
  * The bar was written into the spec before the run (commit `1e46457`, the commit before the M4a code).
  * Nothing was kept, so the net saving is 0.00%.
  * Even with the keep rule switched off, the corpus would grow by 2.87%.
  * CI is green on the PR and on `main`.
* **The general theorems are almost all plumbing.**
  * Most say "for any interval kind `T`, given the lemma that defines `T`, …".
  * Two are trivial.
  * One (disjointness of intervals, `g0322`) is arguably real maths.
* **Putting general theorems inside the file (in-file placement) helped M4a, but didn't change the verdict.**
  * It let 6 of the 26 general theorems use lemmas from their own file.
  * It made the `to_dual`/`to_additive` fix possible, which rescued 18 of 28 theorems.
  * A separate library would have done strictly worse. Since nothing paid for itself either way, the placement made no difference to the outcome.
* **The real reason it failed is simple and robust.** The Mathlib proofs being replaced are already tiny (median 26 characters), and a call to a general theorem costs about as much. No better generalizer could fix that.
* **I agree with moving to a less curated corpus.** The best first choice is **Terence Tao's *Analysis I* companion**: it's on exactly the same Lean and Mathlib commit as paclib, so there's nothing to port. Mathlib's own Archive is a free second corpus. A ready-to-paste prompt is in section 6.

## 2. Are the numbers sound?

| Check | Result |
|---|---|
| Bar fixed before the run | Yes. `1e46457` adds the bar to SPEC §8 and comes before the M4a commit `a74cda6`. The write-up applies it unchanged. |
| Stage A census arithmetic | Family sizes add up: 603 pairs (1,206 theorems) plus 262 families of 3+ (1,192 theorems) = 865 families, 2,398 theorems. 2,398 / 3,832 = 62.58% and 1,192 / 3,832 = 31.11%, both as reported. Within-file and cross-file add up too (777 + 88 families). |
| Stage B outcome table | 420 + 222 + 83 + 73 + 36 + 21 + 8 + 2 = 865 families and 1,109 + 483 + 202 + 423 + 90 + 49 + 36 + 6 = 2,398 theorems. The 30 proved theorems = 21 whole families + 9 from regrouped subfamilies, as stated. |
| "Keep rule ignored" figures | I recomputed them from `scripts/m4a/edits-unkept.json`: 26 general theorems, 55 rewritten members, 13 files; members 2,088 → 1,818 characters, declarations 6,738, net growth 6,468 = **2.87%**; 3 with 3 or more uses; **0** used in 2 files. All match. |
| Kept set | `scripts/m4a/edits.json` is empty (`[]`), consistent with 0 kept. |
| Compile / kernel check | CI (`learned-slice`) re-applies the 26-theorem validation set to the pinned Mathlib and compiles all 13 files. Green on the PR head and on `main`. |

Small points, none of which affects the verdict:

* **One deviation from the prompt.** Families whose members differ in a type or class weren't generalized with class inference, which skips 222 families. This is disclosed, and it doesn't matter, because of the proof-length argument in section 1.
* **The "alias upper bound" mixes two measures.** It divides statement text by a total that is proof text. It's labelled as not counted, so that's fine. Even if you did count it, the 63 closed members would save 2,709 characters of statements, which is still far less than the 6,738 the general theorems cost.
* **The Stage A stop rule I proposed wasn't sharp enough.** It passed easily (31% vs 5%) and still predicted nothing. The lesson is that *how many* families exist says little. *How long the proofs being replaced are* is the number that decides whether abstraction can pay. I've built that into the next prompt.

## 3. Against the bar

| Criterion | Needed | Got |
|---|---|---|
| Net saving | ≥ 2% (fail under 1%) | 0.00% |
| General theorems kept, each covering 3 or more | ≥ 10 (fail under 5) | 0 |
| Used across files | ≥ 3 | 0 |
| Real maths in top 10 | ≥ 5 | at most 1 |
| **Verdict** | | **FAIL** on two separate fail conditions |

## 4. Real maths or boilerplate?

Of the top 10 (ranked by saving, all negative):

* **8 are interval-kind plumbing.** They take "which of `Icc`/`Ico`/`Ioc`/`Ioo`" as an argument, plus the lemma that defines it, and do one step. Example: `T a a = ∅` given `¬a < b → T a b = ∅`.
* **2 are trivial.** One is `(fun x y => T x y) = T`, and the other says any function into `PUnit` gives `unit`. `exact?` finds both in Mathlib.
* **1 is arguably mathematics.** That's `g0322`: "for any interval kind whose intersections are again intervals and which is empty exactly when `¬a < b`, two intervals are disjoint iff `min ≤ max`". It's a real statement, but it only covers 2 lemmas.

The most telling find is in the write-up's §4. The 12-member `image_subtype_val_…` family is already proved in Mathlib by a *private* general lemma. Mathlib's authors already did this generalization by hand where it was worth it.

**Should M4b (constructions) come next?** I agree with the write-up: not on this evidence. 443 families fail because generalizing `Ico` to "some interval" throws away the facts the proof needs. The fix would be an "interval kind" structure, which amounts to redesigning Mathlib's interval API. That's a deliberate Mathlib design choice, not something a learner should invent.

## 5. Which less curated corpus?

Three Mathlib experiments (M1b, M1c, M4a) all leave under 1% for a learned library. The open question is whether that's the **method** or **Mathlib**. The test is to run the same tools on code nobody has polished.

| Priority | Corpus | Why | Cost on the laptop |
|---|---|---|---|
| 1 | **Tao, *Analysis I* Lean companion** (`github.com/teorth/analysis`) | A textbook formalized by one author: it builds ℕ, ℤ, ℚ and ℝ from scratch with many similar induction and ε-style proofs, so it's full of the copy-and-adapt proofs that Mathlib review removes. It also defines its own structures, which would make it a natural test bed for M4b later. | **No porting.** Its `lake-manifest.json` pins Lean v4.36.0 and **the same Mathlib commit as paclib** (`fc4f59e…`), so `lake exe cache get` covers it. Exercises are left as `sorry`, so theorems containing `sorry` must be skipped. |
| 2 | **Mathlib `Archive/` and `Counterexamples/`** | Standalone proofs (Wiedijk's 100 theorems, IMO problems, counterexamples), reviewed more lightly than Mathlib proper. The Euclid–Euler case study already used one of these files. | **Free:** already on disk in `.lake/packages/mathlib`. |
| 3 | **Your own proofs** | The Euclid–Euler case study found real copy-paste in your hand-written proof (the hand clean-up was −42%). That's exactly what paclib is meant to clean. | Only worth it if you have more files. Even 20–30 theorems add a useful data point; they'd need porting to v4.36.0 as Euclid–Euler was. |
| 4 (optional) | **compfiles** (`github.com/dwrensha/compfiles`, olympiad solutions by many contributors) | Less curated, many authors, long competition proofs. | Its current version is on Lean v4.37.0-rc2 with Mathlib `master`, so it only fits if a commit pinned to v4.36.0 exists in its history; otherwise skip. |
| later | Prover-generated proofs (DeepSeek-Prover-V2, Goedel-Prover-V2, …) | Very repetitive, but the repetition is machine boilerplate (`nlinarith [sq_nonneg …]` hint lists). They'd likely "pass" for the wrong reason, and they're pinned to old Lean versions. | Expensive to port; not recommended now. |

A student-solutions fork of *Analysis I* (several people publish their exercise solutions) would be a good fifth corpus later, if one is on the same toolchain.

**How to decide afterwards (fixed in advance, in the prompt):**

* **Corpus is the limit (PASS)** if, on at least one non-Mathlib corpus with 500 or more proved theorems, M1c keeps at least 5 macros used in 2 or more files, the net saving is at least 3% (about 7× Mathlib's), and at least half of the top 10 are real maths or real proof techniques. The method is then worth continuing on that kind of code.
* **Method is the limit (FAIL)** if every corpus stays under 1%. Then compression as the objective is done, and the useful product is the "find the copy-paste and suggest a lemma" cleanup seen in Euclid–Euler.
* **Inconclusive** in between.

## 6. Prompt for Claude Code on the laptop

Paste everything inside the box.

````text
Next paclib step: rerun the existing pipeline on less curated corpora, to tell whether the
weak results so far (M1b −0.77%, M1c −0.41%, M4a 0.00%) come from the method or from Mathlib.
No new compression machinery: reuse M1c (tactic-level compression with the compile check) and
the M4a Stage A census, with the same metrics, so results compare directly with docs/M1c.md and
docs/M4a.md. Read SPEC.md, docs/M1c.md, docs/M4a.md and docs/case-studies/euclid-euler first.

Machine and rules.
- Laptop with 8 GB RAM. Use `lake exe cache get`; never build Mathlib from source. At most 3
  Lean jobs in parallel (about 1 GB each). If building a corpus project's own files gets tight on
  memory, build them one module at a time.
- Work on a new branch, open a PR when done, and merge it once CI is green.
- Only ask me about real design decisions; otherwise choose what fits SPEC.md and record the
  choice in the write-up.
- Do not commit third-party corpus sources into the repo. Pin each corpus by repository URL and
  commit hash, fetch it in the scripts, and commit only our edits files and results. Record each
  corpus's licence in the write-up (SPEC §6 asks for this).
- Keep every corpus out of paclib's default `lake build`.

Before running anything, add the decision bar below to SPEC.md (§6 or §8, as a new milestone
"M1d: corpus study"), and say in the write-up that it was fixed before the run.

Corpora, in priority order.
1. Terence Tao's "Analysis I" Lean companion, github.com/teorth/analysis (latest main commit; pin
   the hash). Its lake-manifest pins Lean v4.36.0 and the same Mathlib commit as paclib
   (fc4f59e577feb1a4956671bc04ac18aaaf8cd842), so the Mathlib cache is shared. Use only its Lean
   sources for the book (the `Analysis` library); skip files that need its documentation tooling
   (verso, doc-gen4) if they can't be elaborated without it, and report which were skipped. Many
   exercises are `sorry`: exclude every theorem whose proof contains `sorry` (or depends on a
   sorried declaration) and report how many were excluded.
2. Mathlib's Archive/ and Counterexamples/ directories, already in .lake/packages/mathlib at the
   pinned commit.
3. Optional: compfiles (github.com/dwrensha/compfiles), only if a commit in its history pins Lean
   v4.36.0 and the same Mathlib commit; otherwise skip it and say so.
4. The Euclid–Euler original proof (CaseStudies/EuclidEuler/Original.lean) as a tiny "Lucas's
   own style" corpus, reported separately and not counted towards the bar.

For each corpus:
- Extract with `lake exe paclib tactics` (written theorem/lemma commands only, generated
  declarations excluded, as in M1c). Report files, theorems, proved theorems, proof characters,
  share of `by` proofs, and median proof length (all proofs, and `by` proofs).
- Run M1c in full: selection, library compile, rewrite every file, compile, revert, repeat; also
  the optimistic bound (3-character names, --generic, windows up to 10, up to 6 parameters).
  The compiled rewrites must be re-checked in CI as scripts/m1c/check.py does (one edits file per
  corpus).
- Run the M4a Stage A census and report it as in docs/M4a.md §3, plus one extra number: the
  median proof length of family members. Run M4a Stage B only if that median is at least 100
  characters (M4a showed a one-line use costs about 30 characters, so shorter proofs cannot pay).
- Report the top 20 abstractions with their Lean text, uses, proofs and files, and give an honest
  "mathematics, proof technique, or plumbing" verdict for the top 10.
- Run the Mathlib corpus numbers from docs/M1c.md alongside as the baseline (no need to rerun).

Decision bar (fixed before the run).
- Gate: every kept abstraction and every rewritten proof compiles, also in CI.
- CORPUS IS THE LIMIT (pass) if, on at least one non-Mathlib corpus with 500 or more proved
  theorems: M1c net saving of at least 3%, at least 5 kept abstractions used in 2 or more files,
  and at least 5 of the top 10 judged real mathematics or a real proof technique rather than
  plumbing.
- METHOD IS THE LIMIT (fail) if every corpus's M1c net saving is under 1%.
- INCONCLUSIVE otherwise. If a corpus has fewer than 500 proved theorems, report it but say it is
  too small to decide on its own.

Write-up: docs/M1d.md in the style of docs/M1c.md: corpora (with commits, licences, exclusions),
a results table across corpora with the Mathlib baseline, the census per corpus, top abstractions
with before/after examples, the honest verdict section, limitations, and a clear
pass/fail/inconclusive verdict against the bar with a recommendation for what to do next. Add a
scripts/m1d.sh that reproduces the run end to end.
````
