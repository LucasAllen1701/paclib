# Join: one lemma for statements that differ in a constant or a type

2026-12-30, last changed 2027-01-02. The antiunifier ([SPEC §7](../SPEC.md#7-when-two-statements-are-the-same)) finds statements that are the same up to the names of variables. Statements that differ in a constant, an
operation, a relation, a numeral or a type were only listed, as [near-misses](antiunifier-near-misses.md). `paclib join` looks for one lemma that
covers such a group.

## 1. What it should do

Given two or more theorems, or the theorems and steps of whole files, find a general lemma of which each statement is a case, with a proof.

- **Every statement comes back.** Lean's kernel checks the lemma, and each statement as a case of it.
- **The lemma is worth stating.** It follows the rules for general forms ([SPEC §9.4](../SPEC.md#94-general-forms)), and one call of a tactic or of one lemma does not prove it.
- **If one statement covers the others already**, it says so and writes nothing new.
- **If there are two general lemmas and neither follows from the other**, it keeps both (project owner, 2027-01-02).
- **It only reports.** [`factor.py`](factor.md) changes the files.

## 2. Using it

```lean
import Paclib.Tactic.Gen

theorem mul_two_nonneg (n : ℕ) : 0 ≤ (n : ℤ) * 2 := by positivity
theorem mul_three_nonneg (n : ℕ) : 0 ≤ (n : ℤ) * 3 := by positivity

generalize_decl mul_pos_nonneg := mul_two_nonneg, mul_three_nonneg
-- (n2 : ℤ) (h : 0 < n2) (n : ℕ) : 0 ≤ ↑n * n2
```

`#generalize a, b` shows the lemma, and `generalize_decl name := a, b, …` adds it. If one of the theorems covers the others already, the command says
so. If there are two general lemmas and neither follows from the other (§3), the second is added as `name'`. More examples, which CI runs, are in `scripts/gen/JoinExamples.lean`.

On whole files, `paclib join` compares all theorems and all steps of their proofs:

```
lake build paclib
python3 scripts/gen/join.py OUT Mathlib.Topology.Order.Basic …       # built modules, or files of the corpora
```

It writes one JSON line for each near-miss that it looked at, with the outcome:

| Outcome | What it means |
|---|---|
| `joined` | There is a lemma that covers the statements, and the rules keep it |
| `case` | One of the statements covers the other as it stands, so no new lemma is needed |
| `known` | The same, and the proof of the covered one uses the other already |
| `shallow` | There is a common lemma, but one call proves it (a tactic without lemmas, or one lemma), or its proof uses at most one |
| `weak` | There is one, but a rule of SPEC §9.4 does not keep it, usually because it assumes what it says |
| `none` | None was found, with the reason for each way that was tried |

The tool only reports. [`factor.py`](factor.md) writes the lemmas and the calls into the files.

## 3. How it works

**Which statements are compared.** Those whose conclusions have the same shape, whatever the constants in them are. Two are a near-miss if they
differ in at most two parts and at least half of the constants stay. Left out are pairs that `to_additive` could make from each other, branches of a
distinction of cases that cannot occur, and steps that assume a statement of their own shape, such as the step of an induction.

**Where the common lemma comes from.** That a general statement is true in two cases does not make it true, so the lemma has to come with a proof.
The tool tries these ways:

1. If only the hypotheses differ: does one statement cover the other as it is?
2. Take the proof of the first and turn the parts that differ into variables, with what the proof uses about them as hypotheses. This is the
   [generalizer](generalize.md).
3. The same with the proof of the second.
4. Compare the two proofs step by step. Where they use different lemmas, the common lemma gets a hypothesis.
5. State what the statements have in common, and try to prove it with one call of a tactic.

It takes the lemma with the fewest new hypotheses. Since 2027-01-02, ways 2 and 3 are both tried, because each of the two proofs can give a general lemma and these can differ. If one of them
follows from the other, the stronger one is kept. If neither does, both are kept (project owner, 2027-01-02). The numbers in §7 to §9 are from before this.

**Both statements have to come back.** Each hypothesis of the common lemma is proved for the parts of the other statement: by its own hypotheses,
by the lemmas that its proof uses, by the lemma with the corresponding name (`Set.mem_Ioo` for `Set.mem_Icc`), or by one call of a tactic. Lean's
kernel checks the common lemma and both statements as cases of it. Then the other statements of the same shape are tried, so that a family gets one
lemma and not one for each pair.

**The rules.** Those of SPEC §9.4 for general lemmas: no hypothesis may be a step of the proof or nearly the theorem. They were written for one
original. Here each hypothesis has been proved for two different constants, so we let one that is a step of the proof stay if it is a short fact about
the new variables only, such as `0 < n` or `∀ i k, layer (beam i k) = i`. This reading is ours. If it should be stricter, it is one condition in `judge`
(`Paclib/Tactic/Gen/Join.lean`).

## 4. How it is tested

**In CI.** `scripts/gen/JoinExamples.lean` has small examples, and Lean fails on the file if one of them gets another lemma.

**On files not seen before**, each time with a bar that was written down first. It missed both bars:

| | Files | What came out | Bar | |
|---|---|---|---|---|
| First version (§6, §7) | 40 of Mathlib and the 28 held-out files of A1 | 3 of 30 general lemmas worth stating, and none of 23 lemmas that were written by hand | 15 and 5 | **FAIL** |
| Second version (§8, §9) | 40 more of Mathlib and 40 outside it | 8 general lemmas, 4 of them worth stating | 15, and half of them | **FAIL** |
| A standard form for statements, and unfolding definitions (§10, §11) | the same 80 | no new general lemma from either | 2 worth stating | **Neither was kept** |

So it works as intended on what it finds, but such lemmas are rare in finished files.

## 5. What it can't do yet

* **It does not find most of what people merge by hand.** See the gold merges in §7. Repeated passages inside a proof are the work of `paclib common`.
* **It only reports.** Writing the lemma into a file and replacing the statements by calls is the work of [`factor.py`](factor.md), which does it for all kinds of repeats.
* **A lemma can be more special than needed**, such as `Solvable (3 * m + n)` for `Solvable k`: what the statements share stays as it is.
* **Long proofs** (more than 20,000 subterms) are not compared step by step.
* **Names of new variables** come from the constants they replace, so a person should rename them.

## 6. The first bar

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

## 7. The first result: FAIL

The version of commit fdb3b6c, run on 2026-12-30. It compared 2,726 pairs, of which 1,030 are near-misses.

| | Measure | Bar | Result |
|---|---|---|---|
| 1 | Rejected by the kernel | at most 1% | 1 of about 1,950: pass |
| 2 | General lemmas kept | 20, from 10 files | 78, from 21 files: pass |
| 3 | Worth stating, of 30 | 15 | **3: fail** |
| 4 | Useful cases, of 20 | 15 | 15: pass |
| 5 | Gold merges found | 5 of 23 | **0: fail** |

The 30 lemmas with their marks are in [join-marks-1.md](join-marks-1.md). What went wrong:

* **8 of the 30 come from theorems without a proof.** Some files are a textbook with exercises, where the proof is `sorry`. Anything follows from
  that, so the tool "generalized" `A ∩ B = B ∩ A` to any relation. We should have seen this before the run.
* **Most of the others are trivial steps.** In H-form a proof has many small steps, and two of them that differ in a constant often need no more
  than one call of a lemma of Mathlib.
* **The gold merges are mostly not of this kind.** 11 of the 23 come only from passages that the proofs share, not from two
  statements that are alike. The tool only compares statements that are there. In the others the statements differ inside a hypothesis or a proof, and it does not find the way back
  to both. Two come near: `chainLeft … ≠ 0` and "a point on the line is collinear with it" are found in a more special form.

What changed after it:

* Theorems whose proof uses `sorry`, and deprecated ones, are left out.
* A lemma is `shallow` if one call proves it: `simp`, `omega` or `grind` without lemmas, or one lemma that exists, by the exact? rule of SPEC §9.1.
* A new hypothesis may not say what a new variable is (`c = x`), or be much longer than the theorem. A lemma may not have a variable twice that
  the statements have once.
* A statement that the proof of the other one rests on is no longer a case of it.

## 8. The second bar

Written on 2026-12-30, before the second version ran on any of these files. The files of the first run count as read, so there are new ones:
40 more modules of Mathlib (`join_sample.py files 2`), and 40 files from Mathlib's Archive and Counterexamples and from compfiles that no experiment of
paclib has used (`join_sample.py outside`), as they are, not in H-form. One run, 90 seconds of joining for each file.

| | Measure | Bar |
|---|---|---|
| 1 | Rejected by the kernel | at most 1% |
| 2 | General lemmas kept | at least 15, from at least 10 files |
| 3 | Worth stating, of 30 at random, or of all if there are fewer | at least half |
| 4 | Useful cases, of 20 at random | at least 15 |

They are read as in §6. Finding the gold merges is not part of it: the first run showed that most of them are another problem.

## 9. The second result: FAIL

The version of commit e4aaac5, run on 2026-12-30. It compared 1,449 pairs, of which 718 are near-misses.

| | Measure | Bar | Result |
|---|---|---|---|
| 1 | Rejected by the kernel | at most 1% | none: pass |
| 2 | General lemmas kept | 15, from 10 files | **8, from 8 files: fail** |
| 3 | Worth stating, of all 8 | half | 4: pass, just |
| 4 | Useful cases, of 20 | 15 | 15: pass, just |

All 8 lemmas and the 20 cases are in [join-marks-2.md](join-marks-2.md). The best ones:

* `(∀ x, f (conj x) = conj (f x)) → ∀ x : ℝ, ↑(f ↑x).re = f ↑x`, for seven theorems of Mathlib about `sin`, `cos`, `tan`, `cot`, `sinh`, `cosh` and `tanh`.
* `x ^ 2 = x + 1 → fibRec.IsSolution fun n => x ^ n`, for the golden ratio and its conjugate.
* `∑ i, i * X (i + n) = ∑ j, (j - n) * X j` over `ZMod 5`, for two steps of a proof of USAMO 2011 P2 that are copies with 2 and 3.

**Why there are so few.** We read 30 near-misses at random from the 642 that the tool did not keep. In none of them did we see a common lemma worth
stating. Most are a pair for `≤` and `<`, or for a structure and its dual, where the only common form assumes the theorem. That is a small sample
and our own reading, but it says that such lemmas are rare in finished files, more than that the tool misses them.

**Two changes after it**, from the cases that were marked "no" or that leave nothing to do. The table is for the version without them.

* A statement whose two sides are the same by definition is a case of another one only if that shows without unfolding definitions.
* `known` is an outcome of its own. In the sample, 7 of the 15 useful cases are of this kind.

## 10. Standard form and unfolding: what would count

Written on 2027-01-02, before either change was built. Agreed with the project owner on 2027-01-01: two changes are tested, each on its own, and one stays only
if it finds new lemmas worth stating.

1. **Standard form.** Private copies of the statements are rewritten before they are compared: "not" is pushed inwards, only `<` and `≤` are used, and a
   hypothesis `A ∧ B` becomes two. The order of hypotheses does not count already (§3), since each one is matched with the one of the other statement that fits best.
2. **Unfolding.** If two statements do not match as written, the outermost definitions that differ are unfolded by one layer and the statements are compared
   again, up to three times. Basic types such as `ℝ` stay closed.

**The files** are the 80 of the second run (§8), with the same settings: 90 seconds of joining for each file. Each change is compared with the version of main of
2027-01-02 (fde8718), run again on these files, since join has changed since §9. Development uses other files only: those of the first run (§6), and small examples.
The pair of `Compfiles.Usa2005P6` that suggested the standard form is one of those examples, so it does not count as a find.

**New** is a lemma (`joined`, or a case of one statement) that covers two statements which no line of main's run puts under one lemma.

| | Measure, for each change | Bar |
|---|---|---|
| 1 | Rejected by the kernel | at most 1% |
| 2 | New general lemmas worth stating | at least 2 |
| 3 | Share of the new general lemmas that are worth stating | at least a third |
| 4 | Lemmas worth stating that main finds and the change loses | none |

All new general lemmas are marked, or 30 at random if there are more, by the rule of §6: a mark that could go either way is a "no". New cases are marked too (20 at
random if there are more) and reported, but they do not decide: the question is whether there are new lemmas to state.

## 11. Standard form and unfolding: the result

2027-01-02, on the 80 files. **Neither change finds a new general lemma, so neither is kept.** Measure 2 of §10 asked for two.

| | main | standard form | unfolding |
|---|---|---|---|
| Pairs compared | 1,444 | 1,427 | 9,164 |
| Near-misses tried | 710 | 696 | 1,395 |
| Rejected by the kernel | 0 | 0 | 0 |
| General lemmas kept | 8 | 9 | 9 |
| **New general lemmas** (bar: 2 worth stating) | | **0: fail** | **0: fail** |
| New cases of one statement | | 0 | 23 |
| Lemmas of main that are lost | | 0 | 0 |

Main keeps the same 8 lemmas as in §9. The ninth one is the same in both columns: `0 ≤ (b - n) * (c - m)` from `n ≤ b` and `m ≤ c`, for five steps of `Imo1992P1`. Main puts
these five under one lemma too, and leaves that out as a single call of `mul_nonneg`.

**The standard form** has little to do. Of the 4,952 statements in the 80 files, 147 change at all, and no two become the same. Finished files already follow
Mathlib's style, which prefers `<`, `≤` and pushed-in negations. The pair of `Usa2005P6` does match now, and `2 ≤ n → 2 ≤ ↑n` and `100 ≤ n → 100 ≤ ↑n` are seen as two cases of
one form. But the only lemma behind them is `Nat.cast_le`, which Mathlib has.

**Unfolding** works as intended on the examples: "`2 * x + 1` is injective" and "`5 * x + 1` is injective on a set" get the common lemma for `n * x + 1` with `n ≠ 0`. On the 80 files it took a second look
at 414 pairs. None gave a general lemma that the rules keep and that is more than one call. What it does find is cases, mostly a statement about all points, or about the points of a set, that follows from the one
about a single point. Of 20 drawn at random from the 23:

* **1 would save something.** `SmoothPartitionOfUnity.contMDiff_finsum_smul` is `contMDiffAt_finsum` at every point, but Mathlib proves both from the start.
* **8 are right, but there is nothing to do,** since the proof is one call already, such as `DifferentiableOn.snd` from `DifferentiableWithinAt.snd`.
* **11 are empty.** In 9 of them `x < z` unfolds to `¬ z ≤ x`, and then `y < x → ¬ x ≤ y` "covers" every statement that ends in `<`.

We also read 20 of the 492 second looks that gave nothing, drawn at random. In none of them did we see a common lemma worth stating. Definitions in Mathlib usually come with lemmas that say
what unfolding them would show, so a library that is finished has little left to find this way.

Four files ran out of time, so we ran unfolding on them again with 400 seconds instead of 90. The second look then finished in all four, and there was still no new general lemma. The standard form
changes no statement in the two files that it did not finish.

**What this does not say.** These are finished files. Drafts, where people write `¬ a < b` or state the same fact in two ways, could be different, and we did not try any. The code was taken out again. It is in
the history of the repository (commit 61cb66d, `Paclib/Tactic/Gen/Variant.lean`, with the options `--standard` and `--unfold 3` of `paclib join`).

## 12. Running it again

The raw output is not in the repository, since it can be made again:

```
lake build paclib
scripts/m1d/fetch.sh                                        # compfiles, for the files outside Mathlib
lake env lean --run scripts/gen/Twins.lean TWINS            # the pairs of `to_additive`
python3 scripts/gen/join_sample.py files 2 > FILES          # or: files, outside
python3 scripts/gen/join.py OUT --jobs 4 --seconds 90 --twins TWINS @FILES
python3 scripts/gen/join_sample.py marks joined 30 OUT/*.jsonl
```

The 80 files of the second run took about ten minutes on four cores.
