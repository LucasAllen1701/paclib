# Review of C1 (the lemma-suggester test), and what to do now

*Independent check of PR #11 (branch `c1-lemma-suggester`, head `86101d2`, open, not yet merged): `docs/C1.md`, `docs/M1-summary.md`, `scripts/c1/`, the per-file records in `data/c1/` and the bar in `SPEC.md` §8. No code was changed.*

## 1. Bottom line

* **The numbers are sound.** Every per-file total in the records adds up. The "before" sizes match my own M1d extraction for every *Analysis I* and compfiles file. The tallies (372 groups, 78 with a compiling suggestion, 53 new lemmas, 4 files ≥ 10%, 5 files ≥ 5%, median 0.43%) recompute exactly. CI is green on the PR head, including the new `c1-lemmas` job, which re-applies all 16 patches and checks that every original statement is unchanged.
* **The bar was respected.**
  * The bar was committed (`e08e0dc`, 18:05) before the flagger existed.
  * The one amendment (`3bb31ff`, 18:16) came before any sample file was worked on, and it changed nothing in the end: every group was decided, so "attempted" and "flagged" are the same 372.
* **Verdict: FAIL by the bar**, because only 21.0% of groups got a compiling suggestion (FAIL is under 25%).
  * **The FAIL itself is fragile** (section 3). About a third of the flagged groups could never have been helped: their members were already one-line proofs, or corollaries of each other. That's flagger noise, not a suggester failure.
  * **"Not a PASS" is robust.** PASS needs 8 of 24 files to shrink by 10% or more. Only 4 did, and nothing I found would double that.
* **Recommendation: stop paclib here, and treat C1's FAIL as final.** Merge PR #11, which already closes M1 and drops M2. There is one optional, outward-facing step worth considering: offer the three good clean-ups to the upstream projects (section 5).

## 2. Plain breakdown

**What C1 did.** A script flagged 372 groups of repeated proof structure in 24 files (8 per corpus). Claude Code then tried, by a fixed protocol, to replace each group with one stated lemma, and Lean checked the result.

| | *Analysis I* | Archive + Counterexamples | compfiles | All 24 files |
|---|---:|---:|---:|---:|
| Flagged groups | 104 | 78 | 190 | 372 |
| Lemma compiled and paid (kept) | 46 | 4 | 21 | 71 |
| Compiled but made the file longer | 5 | 0 | 2 | 7 |
| **Share with a compiling suggestion** | **49%** | **5%** | **12%** | **21.0%** (bar: FAIL < 25%, PASS ≥ 50%) |
| Files shrinking ≥ 10% | 2 | 0 | 2 | **4** (PASS needs 8) |
| Files unchanged | 1 | 6 | 2 | 9 |

**Where it worked.** It worked in four files, each with a handful of near-copies of one real argument:

| File | Shrink | What the lemma is |
|---|---:|---|
| *Analysis I*, `MeasureTheory.Section_1_3_5` | 20.7% | re-indexing a sum over a bigger finite set (written out 4 times) |
| *Analysis I*, `Misc.erdos_613` | 20.6% | one pigeonhole argument (two 2,400-character copies), plus 7 small `Finset.filter`/`card` helpers |
| compfiles, `Usa2020P2` | 14.7% | "every layer has at least m beams, so there are at least n·m" (6 copies) |
| compfiles, `Imo1990P5` | 10.5% | pure plumbing: a wrapper for "this numeral is a prime power", used 42 times |

So only 3 of the 4 are the move C1 was testing. The fourth is the kind of thing M1c's macros already found.

**Lemma quality.** 30 of the 53 kept lemmas (57%) are real mathematics or a proof technique, against at most 3 of 10 for the M1c/M1d macros. When stating a lemma pays, it usually produces something a mathematician would recognize. It just pays rarely.

**Calibration.** On your Euclid–Euler proof, the flagger found both repeated blocks, and the protocol recovered the key lemma `σ(2^k) = 2^(k+1) − 1`. The file shrank by only 2.9%, against 42% for the hand clean-up (see section 4).

## 3. Is the verdict robust?

**The FAIL hinges on the group share, and that share partly measures the flagger.** I sorted the 294 failed groups by their recorded reasons. This is approximate, by keyword:

| Why the group failed | Groups |
|---|---:|
| Members are already one-line proofs, or corollaries of each other (nothing to factor) | ~124 |
| Rejected on a size estimate, not compiled | 73 |
| Different facts that only look alike, no shared statement | ~54 |
| Mirror images (row/column, left/right, u/v) | ~25 |
| Short repeats over one proof's local hypotheses | ~18 |

* **The first row is flagger noise.** M4a's census groups statements of the same shape, so in Archive and compfiles a "family" is often 12–43 unrelated `X ≠ Y` facts about one geometry configuration. No suggester could help those.
* **With those groups left out**, the share is 78 / 248 = **31%**. That's INCONCLUSIVE rather than FAIL.
* **The write-up's own sensitivity check** (all 73 estimated groups compile) gives 40.6%, also INCONCLUSIVE.
* **Neither reaches 50%**, and neither moves the file criterion at all.

**The suggester's effort was light.** It used 133 minutes of a 1,080-minute budget, about 20 seconds per group. Most "failed, tried" groups were decided by reading, not by a Lean attempt. The column name overstates this, and the write-up's limitations section says so. More effort would mostly turn mirror-image groups into "compiles, does not pay", which raises the group share but not the shrink.

**So:** FAIL by the letter, INCONCLUSIVE on a fair reading of the group criterion, and **not PASS on any reading**.

## 4. A flaw in my own protocol

The prompt I wrote said "no other golfing": proofs could only be changed to call the new lemma. The calibration shows the cost of that rule. The Euclid–Euler clean-up saved 42% mostly by *restructuring the proof around* its lemma, which C1 forbade. So C1's shrinks are a **lower bound** for "state a lemma, then rewrite around it".

I don't think this changes the decision:
* **Most files had nothing to restructure around.** Restructuring needs a kept lemma, and 9 files got none.
* **Most of the rest are far from 10%.** Of the 11 files that kept lemmas but stayed under 10%, only one (`Section_1_2_1`, at 8.1%) is close.
* **Allowing free rewriting tests a different thing.** It turns C1 into "have Claude golf the proof", which is what ImProver and ProofOptimizer already study. It no longer tests whether *flagging repeated structure* is the useful step.

It's still the honest caveat to carry into any write-up.

## 5. Recommendation

1. **Stop paclib as a research project.**
   * **The question has been answered from several directions, each with a pre-registered bar.** Learned abstractions don't compress human Lean proofs (M1b–M1d). A flag-then-suggest clean-up tool doesn't find enough places where a lemma pays (C1).
   * **The positive result is real but narrow.** When an author wrote the same *argument* several times, stating it once gives a real lemma and a 10–20% smaller file. A careful reader spots those cases without a tool.
2. **Merge PR #11.** It carries the M1 write-up, the M1d fixes, the C1 data and the SPEC status changes, with CI green.
3. **Add C1 to `docs/M1-summary.md`** as its last section, so one document tells the whole story. That covers the negative result, the lemma-quality contrast (57% vs at most 30%) and this section's protocol caveat. It's a reasonable Lean Zulip post as it stands.
4. **Optional and outward-facing: offer the three good clean-ups upstream.**
   * `sum_subtype_extend` (*Analysis I*, `Section_1_3_5`);
   * the pigeonhole lemma in `erdos_613` (*Analysis I*);
   * `mul_le_card_of_fiber` (compfiles, `Usa2020P2`).

   Each is a self-contained PR against `teorth/analysis` or `dwrensha/compfiles`. Each would need porting to those repositories' current versions, and the maintainers may prefer their own style. I haven't done anything here, because opening PRs on other people's repositories is your call.

## 6. Small points in `docs/C1.md`

* §2 "failed, tried" counts groups decided by reading as well as by a Lean attempt. A split such as "judged" vs "attempted in Lean", or at least a sentence under the table, would make the 21% easier to read.
* §0 could add one line saying that about a third of flagged groups had members that were already one-liners or corollaries, so the group share measures the flagger as much as the suggester. §7 nearly says this.
* §4 example 5 (`Imo1990P5`) is one of the four ≥ 10% files, and it's plumbing. Say so in §0's bullet, since it means only 3 files cleared 10% through the move C1 was testing.
